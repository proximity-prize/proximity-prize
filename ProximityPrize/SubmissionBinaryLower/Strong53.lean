import ProximityPrize.SubmissionBinaryLower.EvenTotal74
import ProximityPrize.SubmissionBinaryLower.EvenWeight74
import ProximityPrize.SubmissionBinaryLower.Charge32Extra71
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.PriceRate74x0
set_option Elab.async false
set_option linter.all false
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
variable {F:Type} [Field F] {S:Source F} {a b p:F[X]}
private theorem mid47 (f:Frame S 256 8192 a b p)
  (lo:4096< S.U.natDegree) (hi:S.U.natDegree<4480):
  Cut S ((8192+3*S.U.natDegree)/5):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=33:=by omega
 by_cases small:S.e.natDegree=16
 .by_cases eq:S.U.natDegree=4224
  .have step:S.U.natDegree=256*S.e.natDegree+128:=by omega
   obtain ⟨u,v⟩:=f.axes rfl step cc
   apply grid u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   .omega
   .decide
  .have step:S.U.natDegree=256*S.e.natDegree+256:=by omega
   obtain ⟨u,v⟩:=f.axes rfl step cc
   apply grid u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   .omega
   .decide
 .let T:=S.U.natDegree-256*S.e.natDegree
  have low:512<= T:=by unfold T;omega
  have high:T<=4352:=by unfold T;omega
  have step:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
  obtain ⟨u,v⟩:=f.axes rfl step cc
  apply grid u v (flat S) 2 1 0 330 5 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0\/j.val=1:=by omega
   have hj':j'.val=0\/j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
    simp only[hj,hj',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
end NewGrid
structure Caps47 (H z y m:ℤ):Prop extends Caps46 H z y m where
 level16_64:H=16->31000<=y\/192*m<=2097152+67*y
 level64_47:H=64->(y<=8320/\5*m<=8192+3*y)\/65536+z<=8*y
 level32_51:H=32->y<=15744->384*m<=2097152+16*z+131*y
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem uAkU (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem caps47 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps47 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 refine ⟨caps46 A B j J e jn en gd ed num sites,?_,?_,?_⟩
 .intro hh
  have h4:j=4:=uAkU _ 4 hh
  subst j
  exact uCRN A B J e jn en gd ed num sites
 .intro hh
  have h6:j=6:=uAkU _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  by_cases large:65536+B.den.natDegree<=8*U.natDegree
  .exact .inr (by omega)
  have old:=(caps46 A B 6 J e jn en gd ed num sites).level64_46 (by decide)
  change ((U.natDegree:ℤ)<=8320/\3*Mass (A.secondG B) U sites<=8448+(U.natDegree:ℤ))\/65536+(B.den.natDegree:ℤ)<=8*(U.natDegree:ℤ) at old
  refine .inl ⟨by omega,?_⟩
  by_cases sm:S.U.natDegree<=4096
  .have:=bound _ (f.witness (f.direct _ le_rfl))
   omega
  by_cases md:S.U.natDegree<4480
  .have:=bound _ (f.witness (mid47 f (by omega) md))
   omega
  omega
 .intro hh hy
  have h5:j=5:=uAkU _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=8192
  .have:=bound _ (f.witness (f.direct _ le_rfl))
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
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
private theorem uCbX (data:A.TerminalData B r) (x:L) (m:ℤ) {kind:TerminalSiteKind}
 (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.secondNumerator -> n.finalSource=0 -> 0<n.firstNumerator -> n.initialSource=0:=by
 intro n hg hz ha
 have away:kind.isNode=0:=by
  have node:=pr.originY1
  change kind.isNode=1 -> n.finalSource=(if 0<n.secondNumerator then 1 else 0) at node
  rw[if_pos hg,hz] at node
  have cases0:kind.isNode=0\/kind.isNode=1:=by cases kind <;> decide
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
  have H:=congrArg (fun p:K[X]=> (p.map jK).eval x) loc
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
   z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
  exact mul_ne_zero mm (pow_ne_zero 4 dm) H
 rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
def u9V (x:ℕ->ℚ) (z db dt back δ:ℚ):Prop:=
 ReserveRows75 x z db δ back \/
 ∃P:ℤ,ubf.uwV P/\
  (32<=P /\ T60.uAYk P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)) /\
  ubf.upH .even P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z)
theorem uCA6 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
  (j:ℕ) (level:4<=j) (large:32<=((2^j:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (hpower:uADC data j) (dr74:rationalDerivative (rho data)=0)
  : u9V (terminalCoordinates A B r)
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
 have sds:terminalSupport ds ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have dgds:spatialDegree ds=T₀.natDegree:=by rw[uec jK _ (plane_ne tn)]; exact spatialDegree_algebraMap _
 have sdb:terminalSupport db ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sdt:terminalSupport dt ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have dgdb:spatialDegree db=cut.natDegree:=by rw[uec jK _ (plane_ne cn)]; exact spatialDegree_algebraMap _
 have dgdt:spatialDegree dt=pole.natDegree:=by rw[uec jK _ (plane_ne pn)]; exact spatialDegree_algebraMap _
 have sg:terminalSupport g ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sk:terminalSupport k ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sd:terminalSupport d ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sy:terminalSupport y ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sv:uil D ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sb:ui8 D ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj]; omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (plane_ne D.ucc)]
  exact spatialDegree_algebraMap _
 have bd:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by exact_mod_cast usT D cut pole sites
 have low:=umP D sites
 have charge:=u09 A B j J e Jn en df gPow dPow sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 obtain ⟨mn,dz,dy,dc⟩:=uAXL A B input.bn input.width j J e gPow dPow sites
 have caps:=ucG.usJ A B j J e Jn en gPow dPow num43 sites
 have extraFlat71:=ucG.uASU
   (fun f h y=>ucG.uADG.uATX (algebraMap BF64 _) f h y)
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
  have bcz:kind=.zero -> uem D x=0:=by intro h;subst kind;exact up1 atSite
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
 .constructor
  .intro hp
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
   refine ⟨_,_,claim.1,?_,claim.2.2⟩
   simp only[terminalCoordinates] at fees ⊢
   push_cast at fees ⊢
   exact fees
  .intro hp
   have hH:H=64 \/ H=128 \/ H=256 \/ H=512:=by omega
   have hj:5<=j:=by
    by_contra! h
    have small:(2:ℕ)^j<=2^4:=Nat.pow_le_pow_right (by decide) (by omega)
    have smallZ:H<=16:=by dsimp only [H]; exact_mod_cast small
    omega
   have sf:terminalSupport (ext A.layer.next)⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
   have st:terminalSupport (T60.ur9 A)⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
   have fees:=T60.fees76 data input j hj hH J e Jn en gPow dPow hpower dr74 sites sg sr sk sd sy sv sb sf st asum osum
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
section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
theorem pay77_122_0 {i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H)
 (m:Moving77 i b v k r e w a g ds):
  0<=157059470456*i-275329741528*v+73681085305*k+63983785459*r+15589253852*e-83378385151*w+17491926772*(a-a%2)+29091899538*c-184432632320*ds:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain ⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have nlo:2*N<=D:=by clear * - ii; dsimp only[N];omega
 have nhi:D<=2*N+1:=by clear * - ii; dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear * - ii; dsimp only[A];omega
 have a0:2*A<=a:=by clear * - ii; dsimp only[A];omega
 have a1:a<=2*A+1:=by clear * - ii; dsimp only[A];omega
 have eqG:g=16*G:=by clear * - gd;dsimp only[G];omega
 have eqC:c=32*C:=by clear * - hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear * - hc;clear * - hc;omega
 have c1:g<=c+16:=by clear * - hc;clear * - hc;omega
 have eqL:k-r+w=8*Lq:=by clear * - km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear * - ii; dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear * - ii; dsimp only[B];omega
 have er0:r-e=2*R:=by clear * - er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear * - ii; dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear * - ii; dsimp only[S];omega
 have dlow:2*B-Lq<=D:=by
  clear * - loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear * - pos an
  by_cases dp:0<ds
  .have ht:=(pos dp).2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear * - pos kn
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have so2:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear * - pos so
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have posV:ds=0\/v=0:=by
  clear * - pos d0
  by_cases dp:0<ds
  .exact Or.inr (pos dp).1
  .exact Or.inl (by omega)
 have posY:ds=0\/g=0\/e=i:=by
  clear * - pos gn d0
  by_cases dp:0<ds
  .by_cases gp:0<g
   .exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   .exact Or.inr (Or.inl (by omega))
  .exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear * - pos d0
  by_cases dp:0<ds
  .have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  .exact Or.inl (by omega)
 have src1:g=0\/i=0\/e=1:=by clear * - src ii iv vn gn;omega
 have av1:v=0\/a=1:=by clear * - av vn iv ii;omega
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear * - gn gd;clear * - gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear * - gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  .omega
  .omega
 have zlo:0<=Zh:=by clear * - en;dsimp only[Zh];split<;>omega
 have zhi:Zh<=e:=by clear * - en;dsimp only[Zh];split<;>omega
 have matchZ:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear * - gl;dsimp only[Zh];split<;>omega
 have zz:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear * - parts ii iv vn eqL gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  .refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   .obtain ⟨vr,vl,vn⟩:=three hv;omega
   .omega
  .omega
 have gp:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  .exact .inl gz
  .exact .inr (.inl ⟨q,by omega,t,u⟩)
  .dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  .exact .inr (.inr (.inr ⟨q,s,t⟩))
 rw[eqA] at dt ⊢
 change 0<=157059470456*i-275329741528*v+73681085305*k+63983785459*r+15589253852*e-83378385151*w+17491926772*(2*A)+29091899538*c-184432632320*ds
 by_contra! hn
 have hf:157059470456*i-275329741528*v+73681085305*k+63983785459*r+15589253852*e-83378385151*w+17491926772*(2*A)+29091899538*c-184432632320*ds<= -1:=by clear * - hn;omega
 rcases high with q0z0|⟨q0z1x0,q0z1x1,q0z1x2⟩
 .rcases posV with q1z0|q1z1
  .rcases ugX v (0) with q2z0|q2z1
   .linarith only[hf,dt,bn,en,rn,cn,s0,so2,q0z0,q1z0,q2z0]
   .rcases ugX Lq (0) with q3z0|q3z1
    .rcases ugX Lq (-1) with q5z0|q5z1
     .linarith only[hf,dt,ii,bn,iv,en,rn,so,cn,eqL,q1z0,q5z0]
     .rcases ugX k (1) with q6z0|q6z1
      .linarith only[hf,bn,iv,rn,so,eqL,q2z1,q5z1,q6z0]
      .linarith only[hf,dt,ii,bn,iv,en,so,cn,eqL,q1z0,q3z0,q6z1]
    .linarith only[hf,dt,ii,bn,iv,en,so,cn,eqL,q0z0,q1z0,q3z1]
  .linarith only[hf,dt,bn,en,so,cn,s0,det,so2,q0z0,q1z1]
 .rcases ugX Lq (0) with q1z0|q1z1
  .linarith only[hf,dt,d0,bn,en,cn,eqL,s0,so2,q0z1x1,q1z0]
  .rcases gl with q2z0|q2z1
   .linarith only[hf,dt,ii,bn,iv,en,cn,a0,eqL,s0,so2,q0z1x0,q0z1x2,q1z1,q2z0]
   .rcases sh with q3z0|q3z1|q3z2|q3z3
    .rcases src1 with q4z0|q4z1|q4z2
     .linarith only[hf,dt,ii,bn,iv,en,cn,a0,eqL,s0,so2,q0z1x0,q0z1x2,q1z1,q4z0]
     .rcases vz with q5z0|q5z1|q5z2
      .rcases size with q6z0|q6z1
       .linarith only[hf,dt,ii,bn,iv,en,cn,a0,eqL,s0,so2,q0z1x0,q0z1x2,q1z1,q6z0]
       .rcases q6z1 with q7z0|⟨q7z1x0,q7z1x1⟩
        .rcases ugX Lq (2) with q8z0|q8z1
         .rcases ugX A (0) with q9z0|q9z1
          .rcases ugX Lq (1) with q10z0|q10z1
           .linarith only[hf,dt,bn,en,so,an,cn,eqL,q0z1x0,q2z1,q3z0,q4z1,q5z0,q10z0]
           .rcases ugX R (6) with q11z0|q11z1
            .rcases ugX w (19) with q12z0|q12z1
             .linarith only[hf,dt,ii,an,cn,eqL,er0,q0z1x0,q2z1,q3z0,q5z0,q10z1,q11z0,q12z0]
             .linarith only[hf,bn,vn,so,a1,eqL,q0z1x0,q4z1,q7z0,q8z0,q9z0,q12z1]
            .linarith only[hf,ii,en,cn,a1,eqL,er0,q0z1x0,q3z0,q5z0,q7z0,q9z0,q10z1,q11z1]
          .linarith only[hf,bn,en,so,cn,a0,eqL,q0z1x0,q2z1,q3z0,q4z1,q5z0,q8z0,q9z1]
         .rcases ugX Lq (3) with q10z0|q10z1
          .rcases ugX R (6) with q11z0|q11z1
           .rcases ugX A (0) with q12z0|q12z1
            .rcases ugX R (5) with q13z0|q13z1
             .rcases ugX w (21) with q14z0|q14z1
              .linarith only[hf,dt,ii,eu,an,cn,eqL,er0,q0z1x0,q2z1,q3z0,q5z0,q8z1,q10z0,q13z0,q14z0]
              .linarith only[hf,dt,ii,eu,cn,eqL,er0,q0z1x2,q3z0,q4z1,q5z0,q7z0,q8z1,q10z0,q13z0,q14z1]
             .linarith only[hf,ii,en,cn,a1,eqL,er0,q0z1x0,q3z0,q5z0,q7z0,q8z1,q12z0,q13z1]
            .rcases ugX R (5) with q14z0|q14z1
             .linarith only[hf,vn,eu,a0,er0,q0z1x0,q0z1x1,q2z1,q4z1,q12z1,q14z0]
             .rcases ugX w (22) with q15z0|q15z1
              .linarith only[hf,ii,en,cn,eqL,er0,q3z0,q5z0,q8z1,q12z1,q14z1,q15z0]
              .rcases ugX k (13) with q16z0|q16z1
               .linarith only[hf,en,eqL,er0,q0z1x2,q4z1,q7z0,q8z1,q14z1,q16z0]
               .linarith only[hf,ii,cn,a1,eqL,er0,q0z1x0,q3z0,q5z0,q7z0,q10z0,q11z0,q15z1,q16z1]
           .rcases ugX k (13) with q12z0|q12z1
            .linarith only[hf,en,eqL,er0,q0z1x2,q4z1,q7z0,q8z1,q11z1,q12z0]
            .linarith only[hf,ii,en,cn,a1,eqL,er0,q0z1x0,q3z0,q5z0,q7z0,q10z0,q11z1,q12z1]
          .linarith only[hf,dt,en,rn,cn,eqL,q0z1x2,q3z0,q5z0,q7z0,q10z1]
        .rcases ugX Lq (5) with q8z0|q8z1
         .linarith only[hf,dt,bn,en,so,eqL,q0z1x1,q3z0,q7z1x0,q7z1x1,q8z0]
         .rcases ugX G (2) with q9z0|q9z1
          .linarith only[hf,dt,en,eqG,eqL,q0z1x1,q0z1x2,q3z0,q5z0,q7z1x1,q8z1,q9z0]
          .rcases ugX Lq (8) with q10z0|q10z1
           .linarith only[hf,dt,bn,en,so,eqG,c1,eqL,q0z1x1,q3z0,q9z1,q10z0]
           .linarith only[hf,dt,ii,bn,vn,en,so,a1,c1,eqL,q0z1x0,q0z1x1,q3z0,q10z1]
      .linarith only[hf,q2z1,q5z1]
      .rcases size with q6z0|q6z1
       .linarith only[hf,q2z1,q6z0]
       .rcases q6z1 with q7z0|⟨q7z1x0,q7z1x1⟩
        .rcases ugX Lq (2) with q8z0|q8z1
         .rcases ugX k (11) with q11z0|q11z1
          .rcases ugX R (6) with q12z0|q12z1
           .rcases av1 with q13z0|q13z1
            .rcases ugX k (9) with q14z0|q14z1
             .linarith only[hf,dt,bn,vn,so,an,cn,q0z1x0,q2z1,q3z0,q4z1,q5z2,q14z0]
             .linarith only[hf,dt,ii,eu,cn,eqL,er0,q3z0,q8z0,q12z0,q13z0,q14z1]
            .linarith only[hf,bn,vn,eu,so,eqL,er0,q0z1x0,q2z1,q4z1,q8z0,q12z0,q13z1]
           .linarith only[hf,dt,bn,so,cn,a1,er0,q0z1x0,q3z0,q4z1,q5z2,q7z0,q11z0,q12z1]
          .linarith only[hf,dt,ii,iv,cn,a1,eqL,q0z1x0,q3z0,q5z2,q7z0,q8z0,q11z1]
         .rcases av1 with q10z0|q10z1
          .rcases ugX w (21) with q11z0|q11z1
           .linarith only[hf,dt,ii,an,cn,eqL,q0z1x0,q2z1,q3z0,q5z2,q8z1,q10z0,q11z0]
           .rcases ugX Lq (3) with q12z0|q12z1
            .rcases ugX A (0) with q13z0|q13z1
             .linarith only[hf,a1,q0z1x0,q0z1x2,q4z1,q5z2,q7z0,q11z1,q13z0]
             .rcases ugX k (13) with q14z0|q14z1
              .linarith only[hf,eqL,q0z1x2,q4z1,q5z2,q7z0,q8z1,q11z1,q14z0]
              .linarith only[hf,ii,cn,a1,eqL,q0z1x0,q3z0,q5z2,q7z0,q10z0,q12z0,q13z1,q14z1]
            .linarith only[hf,ii,cn,a1,eqL,q0z1x0,q0z1x1,q0z1x2,q3z0,q5z2,q7z0,q10z0,q12z1]
          .rcases ugX R (5) with q11z0|q11z1
           .linarith only[hf,eu,er0,q0z1x0,q0z1x2,q2z1,q4z1,q10z1,q11z0]
           .linarith only[hf,ii,iv,cn,a1,eqL,er0,q0z1x0,q3z0,q5z2,q7z0,q8z1,q10z1,q11z1]
        .linarith only[hf,dt,ii,bn,so,a1,q0z1x0,q0z1x1,q0z1x2,q3z0,q5z2,q7z1x1]
     .rcases size with q5z0|q5z1
      .linarith only[hf,q2z1,q5z0]
      .rcases q5z1 with q6z0|⟨q6z1x0,q6z1x1⟩
       .rcases ugX Lq (3) with q7z0|q7z1
        .rcases av1 with q8z0|q8z1
         .rcases ugX Lq (2) with q11z0|q11z1
          .rcases ugX A (1) with q12z0|q12z1
           .rcases ugX R (6) with q13z0|q13z1
            .rcases ugX Lq (1) with q14z0|q14z1
             .linarith only[hf,dt,bn,iv,so,an,cn,eqL,q0z1x0,q2z1,q3z0,q4z2,q8z0,q14z0]
             .rcases ugX w (19) with q15z0|q15z1
              .linarith only[hf,dt,ii,an,cn,eqL,q0z1x0,q2z1,q3z0,q4z2,q8z0,q14z1,q15z0]
              .rcases ugX i (0) with q16z0|q16z1
               .linarith only[hf,bn,vn,eu,so,eqL,er0,q11z0,q13z0,q15z1,q16z0]
               .rcases ugX k (8) with q17z0|q17z1
                .linarith only[hf,bn,vn,iv,so,q15z1,q17z0]
                .linarith only[hf,dt,cn,a1,eqL,q0z1x0,q3z0,q4z2,q6z0,q8z0,q11z0,q16z1,q17z1]
            .linarith only[hf,ii,bn,so,cn,a1,er0,q0z1x0,q3z0,q4z2,q6z0,q8z0,q12z0,q13z1]
           .linarith only[hf,bn,iv,so,cn,a0,eqL,q0z1x0,q2z1,q3z0,q4z2,q8z0,q11z0,q12z1]
          .rcases ugX R (6) with q12z0|q12z1
           .rcases ugX i (0) with q13z0|q13z1
            .rcases ugX A (2) with q14z0|q14z1
             .rcases ugX w (23) with q15z0|q15z1
              .rcases ugX A (1) with q16z0|q16z1
               .rcases ugX R (5) with q17z0|q17z1
                .rcases ugX w (21) with q18z0|q18z1
                 .linarith only[hf,dt,ii,an,cn,eqL,q0z1x0,q2z1,q3z0,q4z2,q8z0,q11z1,q18z0]
                 .linarith only[hf,eu,er0,q0z1x2,q6z0,q13z0,q17z0,q18z1]
                .linarith only[hf,ii,cn,a1,eqL,er0,q0z1x0,q3z0,q4z2,q6z0,q8z0,q11z1,q16z0,q17z1]
               .linarith only[hf,ii,cn,a0,eqL,q0z1x0,q2z1,q3z0,q4z2,q8z0,q11z1,q15z0,q16z1]
              .linarith only[hf,a1,q0z1x0,q0z1x2,q4z2,q6z0,q13z0,q14z0,q15z1]
             .linarith only[hf,bn,vn,eu,so,a0,eqL,er0,q0z1x0,q2z1,q7z0,q12z0,q13z0,q14z1]
            .rcases ugX k (12) with q14z0|q14z1
             .linarith only[hf,vn,iv,eqL,q0z1x1,q0z1x2,q4z2,q6z0,q11z1,q14z0]
             .linarith only[hf,dt,cn,a1,eqL,q0z1x0,q3z0,q4z2,q6z0,q7z0,q8z0,q13z1,q14z1]
           .linarith only[hf,ii,cn,a1,eqL,er0,q0z1x0,q0z1x2,q3z0,q4z2,q6z0,q8z0,q11z1,q12z1]
         .rcases ugX Lq (1) with q9z0|q9z1
          .linarith only[hf,dt,ii,bn,iv,so,cn,eqL,q0z1x0,q2z1,q3z0,q4z2,q8z1,q9z0]
          .rcases ugX R (6) with q10z0|q10z1
           .rcases ugX k (15) with q12z0|q12z1
            .rcases ugX Lq (2) with q13z0|q13z1
             .rcases ugX i (0) with q14z0|q14z1
              .linarith only[hf,bn,vn,eu,so,eqL,er0,q0z1x0,q2z1,q8z1,q10z0,q13z0,q14z0]
              .rcases ugX R (5) with q15z0|q15z1
               .linarith only[hf,bn,vn,iv,eu,so,eqL,er0,q0z1x0,q2z1,q8z1,q13z0,q15z0]
               .linarith only[hf,dt,iv,cn,eqL,er0,q0z1x0,q3z0,q4z2,q6z0,q8z1,q9z1,q14z1,q15z1]
             .rcases ugX v (0) with q14z0|q14z1
              .rcases ugX R (4) with q15z0|q15z1
               .linarith only[hf,bn,vn,iv,eu,so,eqL,er0,q0z1x0,q2z1,q7z0,q8z1,q15z0]
               .rcases ugX i (0) with q16z0|q16z1
                .rcases ugX R (5) with q17z0|q17z1
                 .linarith only[hf,eu,er0,q0z1x0,q0z1x2,q2z1,q8z1,q16z0,q17z0]
                 .linarith only[hf,eqL,er0,q0z1x0,q4z2,q6z0,q8z1,q12z0,q13z1,q17z1]
                .linarith only[hf,dt,cn,eqL,er0,q0z1x0,q3z0,q4z2,q6z0,q8z1,q13z1,q14z0,q15z1,q16z1]
              .linarith only[hf,iv,eqL,q0z1x0,q0z1x1,q6z0,q8z1,q12z0,q13z1,q14z1]
            .linarith only[hf,dt,ii,iv,cn,eqL,q0z1x0,q3z0,q4z2,q6z0,q7z0,q8z1,q12z1]
           .linarith only[hf,dt,ii,bn,iv,so,cn,er0,q0z1x0,q3z0,q4z2,q6z0,q8z1,q10z1]
        .linarith only[hf,ii,iv,cn,a1,eqL,q0z1x0,q0z1x1,q0z1x2,q3z0,q4z2,q6z0,q7z1]
       .linarith only[hf,dt,ii,bn,so,a1,q0z1x0,q0z1x1,q0z1x2,q3z0,q4z2,q6z1x1]
    .linarith only[hf,dt,ii,bn,iv,en,so,cn,a0,s0,so2,q0z1x0,q2z1,q3z1]
    .linarith only[hf,dt,ii,bn,iv,en,cn,a0,s0,so2,q0z1x0,q0z1x2,q2z1,q3z2]
    .rcases ugX S (1) with q4z0|q4z1
     .rcases vz with q5z0|q5z1|q5z2
      .rcases size with q6z0|q6z1
       .linarith only[hf,q2z1,q6z0]
       .rcases ugX Lq (8) with q7z0|q7z1
        .rcases ugX G (2) with q8z0|q8z1
         .rcases ugX Lq (5) with q9z0|q9z1
          .rcases q6z1 with q10z0|⟨q10z1x0,q10z1x1⟩
           .rcases ugX Lq (2) with q12z0|q12z1
            .rcases ugX w (20) with q13z0|q13z1
             .rcases ugX Lq (1) with q14z0|q14z1
              .linarith only[hf,dt,bn,iv,en,so,an,cn,eqL,s0,so2,q0z1x0,q2z1,q5z0,q14z0]
              .rcases ugX A (0) with q15z0|q15z1
               .rcases ugX R (6) with q16z0|q16z1
                .rcases ugX i (0) with q17z0|q17z1
                 .rcases ugX w (19) with q18z0|q18z1
                  .linarith only[hf,dt,ii,an,cn,eqL,er0,q0z1x0,q2z1,q5z0,q14z1,q15z0,q16z0,q18z0]
                  .linarith only[hf,bn,vn,so,a1,eqL,q0z1x0,q10z0,q12z0,q15z0,q17z0,q18z1]
                 .rcases ugX r (12) with q18z0|q18z1
                  .linarith only[hf,bn,vn,iv,so,an,eqL,q0z1x0,q2z1,q12z0,q18z0]
                  .linarith only[hf,dt,cn,eqL,er0,q5z0,q13z0,q14z1,q15z0,q16z0,q17z1,q18z1]
                .linarith only[hf,dt,ii,en,cn,a1,eqL,er0,q0z1x0,q5z0,q10z0,q14z1,q15z0,q16z1]
               .rcases ugX S (0) with q16z0|q16z1
                .linarith only[hf,ii,bn,en,cn,a0,eqL,so2,q0z1x0,q2z1,q5z0,q12z0,q13z0,q15z1,q16z0]
                .linarith only[hf,dt,ii,en,cn,a0,eqL,s0,q0z1x0,q2z1,q5z0,q13z0,q14z1,q16z1]
             .linarith only[hf,d0,bn,vn,iv,en,cn,a1,eqL,s0,so2,q0z1x0,q10z0,q12z0,q13z1]
            .rcases ugX r (10) with q13z0|q13z1
             .linarith only[hf,dt,vn,iv,en,cn,a0,eqL,q0z1x0,q0z1x1,q2z1,q12z1,q13z0]
             .rcases ugX A (0) with q14z0|q14z1
              .rcases ugX R (5) with q15z0|q15z1
               .rcases ugX i (0) with q17z0|q17z1
                .rcases ugX w (21) with q18z0|q18z1
                 .linarith only[hf,dt,ii,cn,eqL,er0,q5z0,q12z1,q13z1,q14z0,q15z0,q18z0]
                 .linarith only[hf,eu,er0,q0z1x2,q10z0,q15z0,q17z0,q18z1]
                .linarith only[hf,dt,cn,a1,eqL,er0,q0z1x0,q5z0,q10z0,q12z1,q13z1,q14z0,q15z0,q17z1]
               .linarith only[hf,dt,ii,en,cn,a1,eqL,er0,q0z1x0,q5z0,q10z0,q12z1,q14z0,q15z1]
              .rcases posY with q15z0|q15z1|q15z2
               .rcases ugX Lq (3) with q17z0|q17z1
                .rcases ugX R (6) with q18z0|q18z1
                 .rcases ugX w (22) with q19z0|q19z1
                  .linarith only[hf,ii,en,cn,a0,eqL,q0z1x0,q2z1,q5z0,q12z1,q14z1,q15z0,q19z0]
                  .rcases src1 with q20z0|q20z1|q20z2
                   .linarith only[hf,q2z1,q20z0]
                   .rcases ugX k (13) with q21z0|q21z1
                    .linarith only[hf,en,eqL,q0z1x2,q10z0,q12z1,q19z1,q20z1,q21z0]
                    .linarith only[hf,ii,cn,a1,eqL,er0,q0z1x0,q5z0,q10z0,q15z0,q17z0,q18z0,q19z1,q21z1]
                   .rcases ugX R (5) with q21z0|q21z1
                    .linarith only[hf,vn,iv,eu,er0,q0z1x2,q10z0,q19z1,q21z0]
                    .rcases ugX i (0) with q22z0|q22z1
                     .rcases ugX w (23) with q23z0|q23z1
                      .linarith only[hf,ii,cn,a1,eqL,er0,q0z1x0,q5z0,q10z0,q12z1,q15z0,q20z2,q21z1,q23z0]
                      .linarith only[hf,eu,er0,q0z1x2,q10z0,q18z0,q22z0,q23z1]
                     .linarith only[hf,cn,a1,eqL,er0,q0z1x0,q0z1x2,q5z0,q10z0,q12z1,q15z0,q20z2,q21z1,q22z1]
                 .rcases src1 with q19z0|q19z1|q19z2
                  .linarith only[hf,q2z1,q19z0]
                  .rcases ugX k (13) with q20z0|q20z1
                   .linarith only[hf,en,a0,eqL,q0z1x0,q0z1x2,q10z0,q12z1,q14z1,q19z1,q20z0]
                   .linarith only[hf,ii,en,cn,a1,eqL,er0,q0z1x0,q5z0,q10z0,q15z0,q17z0,q18z1,q20z1]
                  .linarith only[hf,ii,cn,a1,eqL,er0,q0z1x0,q0z1x2,q5z0,q10z0,q12z1,q15z0,q18z1,q19z2]
                .linarith only[hf,en,cn,eqL,q0z1x2,q5z0,q10z0,q13z1,q14z1,q15z0,q17z1]
               .linarith only[hf,q2z1,q15z1]
               .rcases ugX Lq (3) with q16z0|q16z1
                .rcases ugX A (2) with q17z0|q17z1
                 .rcases ugX S (0) with q18z0|q18z1
                  .rcases ugX R (6) with q19z0|q19z1
                   .rcases ugX ds (0) with q21z0|q21z1
                    .rcases ugX R (5) with q22z0|q22z1
                     .linarith only[hf,eu,a0,er0,q0z1x0,q0z1x2,q2z1,q14z1,q15z2,q22z0]
                     .rcases src1 with q23z0|q23z1|q23z2
                      .linarith only[hf,q2z1,q23z0]
                      .rcases ugX w (22) with q24z0|q24z1
                       .linarith only[hf,ii,cn,eqL,er0,q5z0,q12z1,q14z1,q15z2,q21z0,q22z1,q24z0]
                       .linarith only[hf,er0,q0z1x2,q10z0,q15z2,q19z0,q23z1,q24z1]
                      .linarith only[hf,cn,a1,eqL,er0,q0z1x0,q5z0,q10z0,q12z1,q15z2,q17z0,q21z0,q22z1,q23z2]
                    .linarith only[hf,eu,er0,af,q0z1x0,q2z1,q3z3,q15z2,q18z0,q19z0,q21z1]
                   .linarith only[hf,ii,cn,a1,eqL,er0,q0z1x0,q3z3,q5z0,q10z0,q12z1,q15z2,q17z0,q18z0,q19z1]
                  .linarith only[hf,dt,s0,q17z0,q18z1]
                 .rcases ugX w (23) with q18z0|q18z1
                  .linarith only[hf,ii,cn,a0,eqL,s0,q0z1x0,q2z1,q3z3,q5z0,q12z1,q15z2,q17z1,q18z0]
                  .rcases ugX R (6) with q19z0|q19z1
                   .linarith only[hf,eu,a0,er0,q0z1x0,q0z1x2,q2z1,q15z2,q17z1,q19z0]
                   .rcases ugX A (3) with q20z0|q20z1
                    .rcases ugX S (0) with q21z0|q21z1
                     .rcases ugX R (7) with q22z0|q22z1
                      .rcases ugX ds (0) with q24z0|q24z1
                       .rcases ugX w (24) with q25z0|q25z1
                        .linarith only[hf,ii,cn,eqL,er0,q5z0,q12z1,q15z2,q17z1,q19z1,q24z0,q25z0]
                        .linarith only[hf,a1,er0,q0z1x0,q0z1x2,q10z0,q15z2,q19z1,q20z0,q25z1]
                       .linarith only[hf,cn,a1,eqL,er0,q0z1x0,q3z3,q5z0,q10z0,q12z1,q15z2,q20z0,q21z0,q22z0,q24z1]
                      .linarith only[hf,ii,a1,er0,q0z1x0,q10z0,q15z2,q18z1,q20z0,q22z1]
                     .linarith only[hf,dt,s0,q20z0,q21z1]
                    .rcases ugX w (24) with q21z0|q21z1
                     .linarith only[hf,ii,cn,a0,eqL,s0,q0z1x0,q2z1,q3z3,q5z0,q12z1,q15z2,q20z1,q21z0]
                     .rcases ugX A (4) with q22z0|q22z1
                      .rcases ugX S (0) with q23z0|q23z1
                       .rcases ugX ds (0) with q24z0|q24z1
                        .linarith only[hf,ii,cn,eqL,q0z1x2,q5z0,q10z0,q12z1,q15z2,q20z1,q21z1,q24z0]
                        .linarith only[hf,ii,cn,a1,eqL,q0z1x0,q3z3,q5z0,q10z0,q12z1,q15z2,q22z0,q23z0,q24z1]
                       .linarith only[hf,eu,a1,s0,q0z1x0,q3z3,q10z0,q15z2,q21z1,q22z0,q23z1]
                      .rcases ugX A (5) with q23z0|q23z1
                       .rcases ugX S (0) with q24z0|q24z1
                        .rcases ugX R (8) with q25z0|q25z1
                         .rcases ugX R (7) with q27z0|q27z1
                          .linarith only[hf,eu,a0,er0,q0z1x0,q0z1x2,q2z1,q15z2,q22z1,q27z0]
                          .rcases src1 with q28z0|q28z1|q28z2
                           .linarith only[hf,q2z1,q28z0]
                           .rcases ugX ds (0) with q29z0|q29z1
                            .linarith only[hf,ii,cn,eqL,er0,q0z1x2,q5z0,q10z0,q12z1,q15z2,q22z1,q27z1,q29z0]
                            .linarith only[hf,bn,vn,a0,eqL,er0,so2,q0z1x0,q2z1,q15z2,q16z0,q22z1,q24z0,q25z0,q28z1,q29z1]
                           .linarith only[hf,cn,a1,eqL,er0,s1,q0z1x0,q5z0,q10z0,q12z1,q15z2,q23z0,q24z0,q27z1,q28z2]
                         .linarith only[hf,dt,ii,cn,a1,eqL,er0,q0z1x0,q5z0,q10z0,q12z1,q15z2,q23z0,q25z1]
                        .linarith only[hf,ii,cn,a1,eqL,s0,q0z1x0,q3z3,q5z0,q10z0,q12z1,q15z2,q23z0,q24z1]
                       .linarith only[hf,bn,eu,cn,a0,eqL,s0,so2,q0z1x0,q2z1,q3z3,q5z0,q15z2,q16z0,q23z1]
                .linarith only[hf,dt,ii,bn,cn,eqL,s0,so2,q0z1x2,q3z3,q5z0,q10z0,q15z2,q16z1]
           .linarith only[hf,dt,d0,bn,iv,en,an,eqL,s0,so2,q0z1x0,q5z0,q9z0,q10z1x0,q10z1x1]
          .linarith only[hf,ii,bn,en,so,a1,eqG,c1,eqL,s0,q0z1x0,q0z1x2,q3z3,q5z0,q8z0,q9z1]
         .linarith only[hf,dt,d0,bn,en,eqG,c1,eqL,s0,so2,q0z1x1,q7z0,q8z1]
        .linarith only[hf,dt,bn,iv,en,so,a0,c1,eqL,s0,so2,q0z1x0,q0z1x2,q5z0,q7z1]
      .linarith only[hf,q2z1,q5z1]
      .rcases size with q6z0|q6z1
       .linarith only[hf,q2z1,q6z0]
       .rcases posY with q7z0|q7z1|q7z2
        .rcases q6z1 with q8z0|⟨q8z1x0,q8z1x1⟩
         .rcases ugX Lq (2) with q10z0|q10z1
          .rcases ugX w (20) with q11z0|q11z1
           .rcases ugX Lq (1) with q12z0|q12z1
            .linarith only[hf,dt,ii,bn,iv,so,an,cn,eqL,q0z1x0,q2z1,q5z2,q7z0,q12z0]
            .rcases ugX A (0) with q13z0|q13z1
             .rcases ugX R (6) with q14z0|q14z1
              .rcases ugX i (0) with q15z0|q15z1
               .rcases ugX w (19) with q16z0|q16z1
                .rcases av1 with q17z0|q17z1
                 .linarith only[hf,dt,ii,an,cn,eqL,q0z1x0,q2z1,q5z2,q7z0,q12z1,q16z0,q17z0]
                 .linarith only[hf,eu,er0,q0z1x0,q2z1,q14z0,q16z0,q17z1]
                .linarith only[hf,bn,vn,so,a1,eqL,q0z1x0,q8z0,q10z0,q13z0,q15z0,q16z1]
               .rcases ugX R (5) with q16z0|q16z1
                .linarith only[hf,bn,vn,iv,eu,so,an,eqL,er0,q0z1x0,q2z1,q10z0,q16z0]
                .linarith only[hf,dt,iv,cn,eqL,er0,q5z2,q7z0,q11z0,q12z1,q15z1,q16z1]
              .linarith only[hf,ii,iv,cn,a1,eqL,er0,q0z1x0,q5z2,q7z0,q8z0,q12z1,q13z0,q14z1]
             .rcases av1 with q14z0|q14z1
              .linarith only[hf,bn,so,cn,a0,eqL,q0z1x0,q2z1,q5z2,q7z0,q10z0,q11z0,q13z1,q14z0]
              .linarith only[hf,a0,q13z1,q14z1]
           .linarith only[hf,bn,vn,iv,so,cn,a1,eqL,q0z1x0,q5z2,q7z0,q8z0,q10z0,q11z1]
          .rcases ugX R (4) with q11z0|q11z1
           .linarith only[hf,vn,iv,eu,an,er0,q0z1x0,q0z1x1,q2z1,q11z0]
           .rcases ugX v (0) with q13z0|q13z1
            .rcases ugX A (0) with q14z0|q14z1
             .rcases ugX R (5) with q15z0|q15z1
              .rcases ugX w (21) with q16z0|q16z1
               .linarith only[hf,dt,ii,cn,eqL,er0,q5z2,q7z0,q10z1,q11z1,q13z0,q16z0]
               .rcases ugX i (0) with q17z0|q17z1
                .linarith only[hf,eu,er0,q0z1x2,q8z0,q15z0,q16z1,q17z0]
                .linarith only[hf,cn,a1,eqL,er0,q0z1x0,q5z2,q7z0,q8z0,q10z1,q11z1,q13z0,q14z0,q17z1]
              .linarith only[hf,ii,cn,a1,eqL,er0,q0z1x0,q5z2,q7z0,q8z0,q10z1,q13z0,q14z0,q15z1]
             .rcases ugX R (5) with q15z0|q15z1
              .linarith only[hf,vn,iv,eu,a0,er0,q0z1x0,q0z1x2,q2z1,q14z1,q15z0]
              .rcases ugX A (1) with q16z0|q16z1
               .linarith only[hf,ii,cn,a1,eqL,er0,q0z1x0,q5z2,q7z0,q8z0,q10z1,q13z0,q15z1,q16z0]
               .rcases ugX i (0) with q18z0|q18z1
                .rcases ugX w (23) with q19z0|q19z1
                 .linarith only[hf,ii,cn,eqL,er0,q5z2,q7z0,q10z1,q13z0,q15z1,q16z1,q19z0]
                 .linarith only[hf,cn,eqL,er0,q0z1x0,q0z1x2,q5z2,q7z0,q8z0,q10z1,q13z0,q15z1,q16z1,q18z0,q19z1]
                .linarith only[hf,cn,a1,eqL,er0,q0z1x0,q0z1x2,q5z2,q7z0,q8z0,q10z1,q13z0,q15z1,q18z1]
            .rcases av1 with q14z0|q14z1
             .linarith only[hf,q13z1,q14z0]
             .rcases ugX R (5) with q15z0|q15z1
              .linarith only[hf,iv,eu,er0,q0z1x0,q0z1x1,q2z1,q13z1,q14z1,q15z0]
              .linarith only[hf,dt,ii,cn,eqL,er0,q0z1x0,q0z1x1,q5z2,q7z0,q8z0,q10z1,q14z1,q15z1]
         .linarith only[hf,dt,ii,bn,vn,so,a1,q0z1x0,q0z1x1,q5z2,q7z0,q8z1x1]
        .linarith only[hf,q2z1,q7z1]
        .rcases q6z1 with q8z0|⟨q8z1x0,q8z1x1⟩
         .rcases ugX R (4) with q9z0|q9z1
          .linarith only[hf,dt,d0,eu,a0,er0,q0z1x0,q0z1x2,q2z1,q7z2,q9z0]
          .rcases ugX Lq (2) with q11z0|q11z1
           .rcases ugX R (5) with q12z0|q12z1
            .linarith only[hf,bn,vn,eu,so,an,eqL,er0,q0z1x0,q2z1,q7z2,q11z0,q12z0]
            .rcases ugX Lq (1) with q13z0|q13z1
             .linarith only[hf,dt,bn,iv,so,cn,a0,eqL,s1,q0z1x0,q2z1,q4z0,q5z2,q7z2,q13z0]
             .rcases ugX A (0) with q14z0|q14z1
              .linarith only[hf,dt,iv,cn,a1,eqL,er0,q0z1x0,q5z2,q7z2,q8z0,q12z1,q13z1,q14z0]
              .rcases ugX R (6) with q15z0|q15z1
               .linarith only[hf,bn,vn,eu,so,a0,eqL,er0,q0z1x0,q2z1,q7z2,q11z0,q14z1,q15z0]
               .linarith only[hf,dt,bn,iv,cn,eqL,er0,s0,so2,q5z2,q7z2,q11z0,q14z1,q15z1]
           .rcases ugX A (0) with q12z0|q12z1
            .linarith only[hf,dt,iv,cn,a1,eqL,er0,q0z1x0,q5z2,q7z2,q8z0,q9z1,q11z1,q12z0]
            .rcases ugX Lq (3) with q13z0|q13z1
             .rcases ugX A (5) with q14z0|q14z1
              .rcases ugX S (0) with q15z0|q15z1
               .rcases ugX R (7) with q16z0|q16z1
                .rcases ugX ds (0) with q18z0|q18z1
                 .rcases ugX R (5) with q19z0|q19z1
                  .linarith only[hf,eu,a0,er0,q0z1x0,q0z1x2,q2z1,q7z2,q12z1,q19z0]
                  .linarith only[hf,iv,cn,a1,eqL,er0,q0z1x0,q0z1x2,q5z2,q7z2,q8z0,q11z1,q18z0,q19z1]
                 .linarith only[hf,iv,cn,a1,eqL,er0,q0z1x0,q3z3,q5z2,q7z2,q8z0,q11z1,q15z0,q16z0,q18z1]
                .linarith only[hf,iv,cn,a1,eqL,er0,s1,q0z1x0,q5z2,q7z2,q8z0,q11z1,q14z0,q15z0,q16z1]
               .linarith only[hf,iv,cn,a1,eqL,s0,q0z1x0,q3z3,q5z2,q7z2,q8z0,q11z1,q14z0,q15z1]
              .linarith only[hf,bn,iv,cn,a0,eqL,s0,so2,q0z1x0,q2z1,q3z3,q5z2,q7z2,q13z0,q14z1]
             .linarith only[hf,bn,iv,so,cn,a1,eqL,s0,q0z1x0,q0z1x2,q3z3,q5z2,q7z2,q8z0,q13z1]
         .linarith only[hf,dt,bn,iv,a0,s0,so2,q0z1x0,q0z1x1,q0z1x2,q5z2,q7z2,q8z1x1]
     .linarith only[hf,dt,ii,bn,iv,en,cn,a1,c1,s0,so2,q0z1x0,q3z3,q4z1]
theorem pay77_122_1 {i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H)
 (m:Moving77 i b v k r e w a g ds):
  0<=41777892656867970424*i-73167884274484477912*v+19590458698527552345*k+16993483438714686611*r-17392159557774143844*e-22187433958340418079*w+4967662019763612788*(a-a%2)+7790925779438597202*c-50808062696946721280*ds+22133533077675637952*(if 0<g then e else 0):=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain ⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have nlo:2*N<=D:=by clear * - ii; dsimp only[N];omega
 have nhi:D<=2*N+1:=by clear * - ii; dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear * - ii; dsimp only[A];omega
 have a0:2*A<=a:=by clear * - ii; dsimp only[A];omega
 have a1:a<=2*A+1:=by clear * - ii; dsimp only[A];omega
 have eqG:g=16*G:=by clear * - gd;dsimp only[G];omega
 have eqC:c=32*C:=by clear * - hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear * - hc;clear * - hc;omega
 have c1:g<=c+16:=by clear * - hc;clear * - hc;omega
 have eqL:k-r+w=8*Lq:=by clear * - km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear * - ii; dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear * - ii; dsimp only[B];omega
 have er0:r-e=2*R:=by clear * - er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear * - ii; dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear * - ii; dsimp only[S];omega
 have dlow:2*B-Lq<=D:=by
  clear * - loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear * - pos an
  by_cases dp:0<ds
  .have ht:=(pos dp).2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear * - pos kn
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have so2:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear * - pos so
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have posV:ds=0\/v=0:=by
  clear * - pos d0
  by_cases dp:0<ds
  .exact Or.inr (pos dp).1
  .exact Or.inl (by omega)
 have posY:ds=0\/g=0\/e=i:=by
  clear * - pos gn d0
  by_cases dp:0<ds
  .by_cases gp:0<g
   .exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   .exact Or.inr (Or.inl (by omega))
  .exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear * - pos d0
  by_cases dp:0<ds
  .have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  .exact Or.inl (by omega)
 have src1:g=0\/i=0\/e=1:=by clear * - src ii iv vn gn;omega
 have av1:v=0\/a=1:=by clear * - av vn iv ii;omega
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear * - gn gd;clear * - gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear * - gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  .omega
  .omega
 have zlo:0<=Zh:=by clear * - en;dsimp only[Zh];split<;>omega
 have zhi:Zh<=e:=by clear * - en;dsimp only[Zh];split<;>omega
 have matchZ:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear * - gl;dsimp only[Zh];split<;>omega
 have zz:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear * - parts ii iv vn eqL gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  .refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   .obtain ⟨vr,vl,vn⟩:=three hv;omega
   .omega
  .omega
 have gp:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  .exact .inl gz
  .exact .inr (.inl ⟨q,by omega,t,u⟩)
  .dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  .exact .inr (.inr (.inr ⟨q,s,t⟩))
 rw[eqA] at dt ⊢
 change 0<=41777892656867970424*i-73167884274484477912*v+19590458698527552345*k+16993483438714686611*r-17392159557774143844*e-22187433958340418079*w+4967662019763612788*(2*A)+7790925779438597202*c-50808062696946721280*ds+22133533077675637952*(Zh)
 by_contra! hn
 have hf:41777892656867970424*i-73167884274484477912*v+19590458698527552345*k+16993483438714686611*r-17392159557774143844*e-22187433958340418079*w+4967662019763612788*(2*A)+7790925779438597202*c-50808062696946721280*ds+22133533077675637952*(Zh)<= -1:=by clear * - hn;omega
 rcases ugX R (-1) with q0z0|q0z1
 .linarith only[hf,eu,rn,er0,q0z0]
 .rcases ugX Lq (-1) with q1z0|q1z1
  .linarith only[hf,dt,d0,ii,bn,iv,eu,cn,eqL,er0,s0,so2,zlo,q0z1,q1z0]
  .rcases ugX w (0) with q2z0|q2z1
   .rcases av1 with q3z0|q3z1
    .linarith only[hf,dt,d0,ii,cn,eqL,er0,s0,det,zlo,q0z1,q1z1,q2z0,q3z0]
    .rcases ugX v (0) with q4z0|q4z1
     .linarith only[hf,dt,ii,rn,cn,eqL,er0,s0,det,zlo,q0z1,q1z1,q2z0,q4z0]
     .rcases posV with q5z0|q5z1
      .rcases ugX Lq (0) with q6z0|q6z1
       .rcases ugX R (0) with q8z0|q8z1
        .rcases ugX w (-1) with q9z0|q9z1
         .rcases matchZ with ⟨q10z0x0,q10z0x1⟩|⟨q10z1x0,q10z1x1⟩
          .rcases zz with q11z0|⟨q11z1x0,q11z1x1,q11z1x2,q11z1x3⟩
           .linarith only[hf,q10z0x0,q11z0]
           .rcases q11z1x2 with q12z0|⟨q12z1x0,q12z1x1,q12z1x2⟩
            .linarith only[hf,q4z1,q12z0]
            .linarith only[hf,eu,er0,q8z0,q12z1x0]
          .rcases vz with q11z0|q11z1|q11z2
           .linarith only[hf,q4z1,q11z0]
           .linarith only[hf,q10z1x0,q11z1]
           .linarith only[hf,dt,ii,iv,cn,eqL,er0,q0z1,q1z1,q5z0,q9z0,q10z1x1,q11z2]
         .linarith only[hf,bn,iv,eu,so,eqL,er0,q4z1,q6z0,q8z0,q9z1]
        .linarith only[hf,dt,ii,iv,en,cn,eqL,er0,zlo,q1z1,q2z0,q5z0,q8z1]
       .linarith only[hf,dt,ii,iv,rn,cn,a0,eqL,er0,zlo,q0z1,q2z0,q3z1,q6z1]
      .linarith only[hf,q4z1,q5z1]
   .rcases matchZ with ⟨q3z0x0,q3z0x1⟩|⟨q3z1x0,q3z1x1⟩
    .rcases zz with q4z0|⟨q4z1x0,q4z1x1,q4z1x2,q4z1x3⟩
     .linarith only[hf,q3z0x0,q4z0]
     .rcases q4z1x2 with q5z0|⟨q5z1x0,q5z1x1,q5z1x2⟩
      .rcases ugX Lq (1) with q6z0|q6z1
       .rcases ugX R (2) with q7z0|q7z1
        .rcases ugX A (7) with q9z0|q9z1
         .rcases ugX Lq (0) with q10z0|q10z1
          .rcases ugX e (0) with q11z0|q11z1
           .linarith only[hf,dt,d0,bn,rn,cn,eqL,s0,so2,zlo,q5z0,q10z0,q11z0]
           .rcases ugX S (0) with q12z0|q12z1
            .rcases ugX A (0) with q13z0|q13z1
             .rcases ugX k (-1) with q14z0|q14z1
              .linarith only[hf,bn,vn,iv,so,eqL,er0,q0z1,q1z1,q11z1,q14z0]
              .rcases ugX i (0) with q15z0|q15z1
               .rcases ugX R (0) with q16z0|q16z1
                .linarith only[hf,bn,vn,eu,so,eqL,er0,q2z1,q10z0,q15z0,q16z0]
                .linarith only[hf,dt,bn,eu,so,cn,eqL,er0,zlo,q5z0,q10z0,q13z0,q16z1]
               .linarith only[hf,dt,bn,eu,cn,eqL,s0,det,so2,zlo,q5z0,q10z0,q14z1,q15z1]
             .linarith only[hf,bn,eu,so,cn,eqL,er0,so2,zlo,q0z1,q5z0,q10z0,q12z0,q13z1]
            .linarith only[hf,dt,bn,eu,rn,cn,eqL,s0,so2,zlo,q5z0,q10z0,q12z1]
          .linarith only[hf,dt,eu,cn,eqL,er0,zlo,q4z1x0,q5z0,q7z0,q9z0,q10z1]
         .rcases ugX R (1) with q10z0|q10z1
          .linarith only[hf,eu,cn,eqL,er0,s0,det,zlo,q4z1x0,q5z0,q6z0,q9z1,q10z0]
          .linarith only[hf,dt,bn,eu,cn,eqL,er0,s0,so2,zlo,q5z0,q6z0,q9z1,q10z1]
        .linarith only[hf,dt,bn,en,eu,cn,er0,s0,det,so2,zlo,q4z1x0,q5z0,q7z1]
       .linarith only[hf,dt,bn,eu,cn,eqL,s0,det,so2,zlo,q4z1x0,q5z0,q6z1]
      .linarith only[hf,q2z1,q5z1x1]
    .rcases high with q4z0|⟨q4z1x0,q4z1x1,q4z1x2⟩
     .rcases vz with q5z0|q5z1|q5z2
      .linarith only[hf,dt,bn,rn,cn,s0,det,so2,zlo,q3z1x1,q4z0,q5z0]
      .linarith only[hf,q3z1x0,q5z1]
      .rcases posY with q6z0|q6z1|q6z2
       .rcases ugX Lq (0) with q7z0|q7z1
        .linarith only[hf,dt,d0,bn,iv,rn,cn,eqL,s0,so2,q2z1,q3z1x1,q5z2,q7z0]
        .linarith only[hf,dt,ii,bn,iv,cn,eqL,s0,so2,q3z1x1,q4z0,q5z2,q6z0,q7z1]
       .linarith only[hf,q3z1x0,q6z1]
       .linarith only[hf,dt,bn,iv,cn,er0,s0,det,so2,q0z1,q3z1x1,q4z0,q5z2,q6z2]
     .rcases ugX R (4) with q5z0|q5z1
      .linarith only[hf,vn,iv,eu,an,er0,q3z1x0,q4z1x0,q4z1x1,q5z0]
      .rcases ugX Lq (8) with q7z0|q7z1
       .rcases ugX G (2) with q8z0|q8z1
        .rcases ugX C (0) with q9z0|q9z1
         .rcases vz with q10z0|q10z1|q10z2
          .rcases sh with q11z0|q11z1|q11z2|q11z3
           .rcases src1 with q14z0|q14z1|q14z2
            .linarith only[hf,q3z1x0,q14z0]
            .rcases ugX Lq (2) with q16z0|q16z1
             .rcases ugX Lq (1) with q17z0|q17z1
              .linarith only[hf,dt,bn,so,an,cn,eqL,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z0,q14z1,q17z0]
              .rcases ugX k (9) with q18z0|q18z1
               .linarith only[hf,bn,vn,so,an,eqL,q3z1x0,q4z1x0,q14z1,q17z1,q18z0]
               .rcases ugX A (0) with q19z0|q19z1
                .rcases ugX R (6) with q20z0|q20z1
                 .linarith only[hf,dt,ii,eu,cn,eqL,er0,q3z1x1,q10z0,q11z0,q16z0,q18z1,q20z0]
                 .linarith only[hf,ii,a1,eqC,c1,eqL,er0,zlo,zhi,q4z1x0,q9z0,q10z0,q11z0,q17z1,q19z0,q20z1]
                .linarith only[hf,ii,bn,so,cn,eqL,zlo,q3z1x1,q10z0,q11z0,q16z0,q18z1,q19z1]
             .rcases ugX R (5) with q17z0|q17z1
              .rcases ugX w (21) with q18z0|q18z1
               .linarith only[hf,dt,ii,an,cn,eqL,er0,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z0,q16z1,q17z0,q18z0]
               .linarith only[hf,eu,eqC,c1,er0,q4z1x2,q9z0,q14z1,q17z0,q18z1]
              .rcases ugX A (0) with q18z0|q18z1
               .linarith only[hf,ii,a1,eqC,c1,eqL,er0,zlo,zhi,q4z1x0,q9z0,q10z0,q11z0,q16z1,q17z1,q18z0]
               .rcases ugX w (22) with q19z0|q19z1
                .linarith only[hf,ii,cn,a0,eqL,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z0,q16z1,q18z1,q19z0]
                .rcases ugX A (1) with q20z0|q20z1
                 .linarith only[hf,a1,eqC,c1,zlo,zhi,q4z1x0,q4z1x2,q9z0,q14z1,q19z1,q20z0]
                 .rcases ugX w (23) with q21z0|q21z1
                  .linarith only[hf,ii,cn,a0,eqL,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z0,q16z1,q20z1,q21z0]
                  .rcases ugX A (2) with q22z0|q22z1
                   .linarith only[hf,a1,eqC,c1,zlo,zhi,q4z1x0,q4z1x2,q9z0,q14z1,q21z1,q22z0]
                   .rcases ugX k (13) with q23z0|q23z1
                    .linarith only[hf,a0,eqC,c1,eqL,zlo,zhi,q4z1x0,q4z1x2,q9z0,q14z1,q16z1,q22z1,q23z0]
                    .linarith only[hf,ii,a1,eqC,c1,zlo,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z0,q11z0,q22z1,q23z1]
            .rcases ugX Lq (2) with q16z0|q16z1
             .rcases ugX R (5) with q17z0|q17z1
              .linarith only[hf,bn,vn,iv,eu,so,an,eqL,er0,q3z1x0,q4z1x0,q16z0,q17z0]
              .rcases ugX Lq (1) with q18z0|q18z1
               .linarith only[hf,dt,bn,iv,so,an,cn,eqL,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z0,q14z2,q18z0]
               .rcases ugX R (6) with q19z0|q19z1
                .rcases ugX i (0) with q20z0|q20z1
                 .rcases ugX w (19) with q21z0|q21z1
                  .linarith only[hf,dt,ii,cn,eqL,er0,q3z1x1,q10z0,q11z0,q14z2,q17z1,q18z1,q21z0]
                  .linarith only[hf,bn,vn,eu,so,eqL,er0,q16z0,q19z0,q20z0,q21z1]
                 .rcases ugX A (0) with q21z0|q21z1
                  .linarith only[hf,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q9z0,q10z0,q11z0,q14z2,q17z1,q18z1,q20z1,q21z0]
                  .linarith only[hf,bn,vn,iv,eu,so,a0,eqL,er0,q3z1x0,q4z1x0,q16z0,q19z0,q21z1]
                .linarith only[hf,dt,bn,so,cn,eqL,er0,q3z1x1,q10z0,q11z0,q14z2,q16z0,q19z1]
             .rcases ugX w (24) with q18z0|q18z1
              .rcases ugX a (4) with q19z0|q19z1
               .rcases ugX R (5) with q20z0|q20z1
                .rcases ugX w (21) with q21z0|q21z1
                 .linarith only[hf,dt,ii,cn,eqL,er0,q3z1x1,q5z1,q10z0,q11z0,q14z2,q16z1,q21z0]
                 .rcases ugX i (0) with q22z0|q22z1
                  .linarith only[hf,eu,eqC,c1,er0,q4z1x2,q9z0,q20z0,q21z1,q22z0]
                  .rcases ugX A (0) with q23z0|q23z1
                   .linarith only[hf,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q5z1,q9z0,q10z0,q11z0,q14z2,q16z1,q22z1,q23z0]
                   .linarith only[hf,vn,iv,eu,a0,er0,q3z1x0,q4z1x0,q4z1x2,q20z0,q23z1]
                .linarith only[hf,ii,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q9z0,q10z0,q11z0,q14z2,q16z1,q19z0,q20z1]
               .linarith only[hf,a1,eqC,c1,eqL,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z0,q11z0,q14z2,q16z1,q18z0,q19z1]
              .linarith only[hf,iv,a1,eqC,c1,eqL,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z0,q11z0,q14z2,q16z1,q18z1]
           .linarith only[hf,dt,bn,iv,rn,cn,a0,s0,so2,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z1]
           .linarith only[hf,dt,bn,iv,cn,a0,s0,so2,zlo,q3z1x0,q3z1x1,q4z1x0,q4z1x2,q10z0,q11z2]
           .rcases src1 with q12z0|q12z1|q12z2
            .linarith only[hf,q3z1x0,q12z0]
            .rcases ugX Lq (3) with q13z0|q13z1
             .rcases ugX Lq (2) with q14z0|q14z1
              .rcases ugX S (0) with q15z0|q15z1
               .rcases ugX k (9) with q16z0|q16z1
                .linarith only[hf,dt,bn,vn,so,an,cn,a0,zlo,q3z1x0,q3z1x1,q4z1x0,q12z1,q16z0]
                .rcases ugX A (0) with q17z0|q17z1
                 .rcases ugX R (6) with q18z0|q18z1
                  .linarith only[hf,dt,ii,eu,cn,eqL,er0,q3z1x1,q10z0,q14z0,q16z1,q17z0,q18z0]
                  .linarith only[hf,dt,ii,a1,eqC,c1,er0,zlo,zhi,q4z1x0,q9z0,q10z0,q16z1,q17z0,q18z1]
                 .linarith only[hf,ii,bn,cn,a0,eqL,so2,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q14z0,q15z0,q16z1,q17z1]
               .linarith only[hf,dt,bn,cn,a0,eqL,s0,so2,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q12z1,q14z0,q15z1]
              .rcases ugX A (5) with q15z0|q15z1
               .rcases ugX S (0) with q16z0|q16z1
                .rcases ugX R (8) with q17z0|q17z1
                 .rcases ugX A (4) with q18z0|q18z1
                  .rcases ugX ds (0) with q20z0|q20z1
                   .rcases ugX A (0) with q22z0|q22z1
                    .rcases ugX R (5) with q23z0|q23z1
                     .rcases ugX w (21) with q24z0|q24z1
                      .linarith only[hf,dt,ii,an,cn,eqL,er0,q3z1x0,q3z1x1,q4z1x0,q10z0,q14z1,q20z0,q23z0,q24z0]
                      .linarith only[hf,eu,eqC,c1,er0,q4z1x2,q9z0,q12z1,q23z0,q24z1]
                     .linarith only[hf,ii,a1,eqC,c1,eqL,er0,zlo,zhi,q4z1x0,q9z0,q10z0,q14z1,q20z0,q22z0,q23z1]
                    .rcases ugX w (22) with q23z0|q23z1
                     .linarith only[hf,ii,cn,a0,eqL,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q14z1,q20z0,q22z1,q23z0]
                     .rcases ugX A (1) with q24z0|q24z1
                      .linarith only[hf,a1,eqC,c1,zlo,zhi,q4z1x0,q4z1x2,q9z0,q12z1,q23z1,q24z0]
                      .rcases ugX k (13) with q25z0|q25z1
                       .linarith only[hf,eqC,c1,eqL,zlo,zhi,q4z1x2,q9z0,q12z1,q14z1,q23z1,q25z0]
                       .linarith only[hf,ii,a1,c1,eqL,zlo,q3z1x1,q4z1x0,q10z0,q13z0,q20z0,q23z1,q24z1,q25z1]
                   .linarith only[hf,ii,a1,eqC,c1,eqL,zlo,q3z1x1,q4z1x0,q9z0,q10z0,q11z3,q14z1,q16z0,q18z0,q20z1]
                  .rcases ugX ds (0) with q19z0|q19z1
                   .linarith only[hf,a0,eqC,c1,eqL,zlo,zhi,q4z1x0,q4z1x2,q9z0,q10z0,q12z1,q14z1,q18z1,q19z0]
                   .linarith only[hf,bn,cn,a0,eqL,er0,so2,q3z1x0,q3z1x1,q4z1x0,q10z0,q12z1,q13z0,q16z0,q17z0,q18z1,q19z1]
                 .linarith only[hf,dt,d0,ii,bn,a1,c1,eqL,er0,so2,zlo,q3z1x1,q4z1x0,q10z0,q13z0,q16z0,q17z1]
                .linarith only[hf,ii,a1,eqC,c1,eqL,s0,zlo,q3z1x1,q4z1x0,q9z0,q10z0,q11z3,q14z1,q15z0,q16z1]
               .linarith only[hf,bn,cn,a0,eqL,s0,so2,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z3,q12z1,q13z0,q15z1]
             .linarith only[hf,dt,bn,eqC,c1,eqL,s0,so2,zlo,q3z1x1,q4z1x2,q9z0,q10z0,q11z3,q13z1]
            .rcases ugX Lq (3) with q14z0|q14z1
             .rcases ugX Lq (2) with q15z0|q15z1
              .rcases ugX R (6) with q16z0|q16z1
               .rcases ugX A (0) with q17z0|q17z1
                .rcases ugX i (0) with q18z0|q18z1
                 .rcases ugX k (9) with q19z0|q19z1
                  .linarith only[hf,bn,vn,eu,so,an,er0,q3z1x0,q4z1x0,q16z0,q18z0,q19z0]
                  .linarith only[hf,dt,ii,eu,cn,eqL,er0,q3z1x1,q10z0,q15z0,q16z0,q17z0,q19z1]
                 .rcases ugX k (8) with q19z0|q19z1
                  .linarith only[hf,dt,bn,vn,iv,so,an,cn,q3z1x0,q3z1x1,q4z1x0,q12z2,q17z0,q19z0]
                  .linarith only[hf,dt,cn,a1,c1,eqL,q3z1x1,q4z1x0,q10z0,q12z2,q15z0,q17z0,q18z1,q19z1]
                .linarith only[hf,bn,vn,iv,eu,so,a0,eqL,er0,q3z1x0,q4z1x0,q15z0,q16z0,q17z1]
               .linarith only[hf,dt,ii,bn,cn,a1,c1,eqL,er0,s0,so2,q3z1x1,q4z1x0,q10z0,q12z2,q15z0,q16z1]
              .rcases ugX S (0) with q16z0|q16z1
               .rcases ugX R (7) with q17z0|q17z1
                .rcases ugX ds (0) with q19z0|q19z1
                 .rcases ugX k (12) with q22z0|q22z1
                  .linarith only[hf,vn,iv,an,eqC,c1,eqL,q4z1x0,q4z1x2,q9z0,q12z2,q15z1,q22z0]
                  .rcases ugX i (0) with q23z0|q23z1
                   .rcases ugX w (21) with q24z0|q24z1
                    .linarith only[hf,dt,ii,an,cn,eqL,q3z1x0,q3z1x1,q4z1x0,q10z0,q12z2,q15z1,q19z0,q24z0]
                    .rcases ugX A (0) with q25z0|q25z1
                     .linarith only[hf,a1,eqC,c1,q4z1x0,q4z1x2,q9z0,q12z2,q23z0,q24z1,q25z0]
                     .rcases ugX k (13) with q26z0|q26z1
                      .linarith only[hf,eqC,c1,eqL,q4z1x2,q9z0,q12z2,q15z1,q23z0,q24z1,q26z0]
                      .linarith only[hf,ii,a1,c1,eqL,q3z1x1,q4z1x0,q10z0,q12z2,q14z0,q19z0,q24z1,q25z1,q26z1]
                   .linarith only[hf,dt,cn,a1,c1,eqL,q3z1x1,q4z1x0,q10z0,q12z2,q14z0,q19z0,q22z1,q23z1]
                 .linarith only[hf,dt,eu,cn,eqL,er0,q3z1x1,q10z0,q11z3,q15z1,q16z0,q17z0,q19z1]
                .linarith only[hf,dt,ii,bn,a1,eqC,c1,eqL,er0,so2,q3z1x1,q4z1x0,q9z0,q10z0,q12z2,q14z0,q16z0,q17z1]
               .linarith only[hf,ii,bn,a1,eqC,c1,eqL,s0,so2,q3z1x1,q4z1x0,q9z0,q10z0,q11z3,q12z2,q15z1,q16z1]
             .linarith only[hf,ii,bn,a1,eqC,c1,eqL,s0,so2,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z0,q11z3,q12z2,q14z1]
          .linarith only[hf,q3z1x0,q10z1]
          .rcases sh with q11z0|q11z1|q11z2|q11z3
           .rcases ugX Lq (1) with q12z0|q12z1
            .linarith only[hf,dt,ii,bn,iv,so,an,cn,eqL,q3z1x0,q3z1x1,q4z1x0,q10z2,q11z0,q12z0]
            .rcases ugX R (6) with q13z0|q13z1
             .rcases av1 with q14z0|q14z1
              .rcases ugX Lq (2) with q15z0|q15z1
               .rcases ugX w (19) with q16z0|q16z1
                .linarith only[hf,dt,ii,an,cn,eqL,q3z1x0,q3z1x1,q4z1x0,q10z2,q11z0,q12z1,q14z0,q16z0]
                .rcases ugX i (0) with q17z0|q17z1
                 .linarith only[hf,bn,vn,eu,so,eqL,er0,q13z0,q15z0,q16z1,q17z0]
                 .rcases ugX k (8) with q18z0|q18z1
                  .linarith only[hf,bn,vn,iv,so,q16z1,q18z0]
                  .linarith only[hf,dt,cn,a1,c1,eqL,q3z1x1,q4z1x0,q10z2,q11z0,q14z0,q15z0,q17z1,q18z1]
               .rcases ugX w (21) with q16z0|q16z1
                .linarith only[hf,dt,ii,an,cn,eqL,q3z1x0,q3z1x1,q4z1x0,q10z2,q11z0,q14z0,q15z1,q16z0]
                .rcases ugX i (0) with q17z0|q17z1
                 .rcases ugX R (5) with q19z0|q19z1
                  .linarith only[hf,vn,eu,eqC,c1,er0,q3z1x0,q4z1x0,q4z1x1,q4z1x2,q9z0,q10z2,q16z1,q17z0,q19z0]
                  .rcases ugX A (1) with q20z0|q20z1
                   .linarith only[hf,ii,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q9z0,q10z2,q11z0,q14z0,q15z1,q19z1,q20z0]
                   .linarith only[hf,eqC,c1,eqL,er0,q3z1x1,q4z1x2,q9z0,q10z2,q11z0,q14z0,q15z1,q19z1,q20z1]
                 .rcases ugX R (5) with q18z0|q18z1
                  .rcases ugX A (0) with q19z0|q19z1
                   .linarith only[hf,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q5z1,q9z0,q10z2,q11z0,q14z0,q15z1,q17z1,q19z0]
                   .linarith only[hf,vn,iv,eu,a0,er0,q3z1x0,q4z1x0,q4z1x2,q18z0,q19z1]
                  .linarith only[hf,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z2,q11z0,q14z0,q15z1,q17z1,q18z1]
              .rcases ugX Lq (2) with q16z0|q16z1
               .rcases ugX R (5) with q17z0|q17z1
                .linarith only[hf,bn,vn,iv,eu,so,eqL,er0,q3z1x0,q4z1x0,q14z1,q16z0,q17z0]
                .rcases ugX i (0) with q18z0|q18z1
                 .linarith only[hf,bn,vn,eu,so,eqL,er0,q3z1x0,q4z1x0,q13z0,q14z1,q16z0,q18z0]
                 .linarith only[hf,dt,iv,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q9z0,q10z2,q11z0,q12z1,q14z1,q17z1,q18z1]
               .rcases ugX R (5) with q17z0|q17z1
                .rcases ugX i (0) with q18z0|q18z1
                 .linarith only[hf,eu,eqC,c1,er0,q3z1x0,q4z1x0,q4z1x2,q9z0,q10z2,q14z1,q17z0,q18z0]
                 .linarith only[hf,dt,iv,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q5z1,q9z0,q10z2,q11z0,q14z1,q16z1,q18z1]
                .linarith only[hf,dt,ii,iv,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q9z0,q10z2,q11z0,q14z1,q16z1,q17z1]
             .rcases av1 with q14z0|q14z1
              .rcases ugX Lq (2) with q15z0|q15z1
               .linarith only[hf,ii,bn,so,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q9z0,q10z2,q11z0,q13z1,q14z0,q15z0]
               .linarith only[hf,ii,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z2,q11z0,q13z1,q14z0,q15z1]
              .linarith only[hf,ii,iv,a1,eqC,c1,eqL,er0,zlo,q4z1x0,q9z0,q10z2,q11z0,q12z1,q13z1,q14z1]
           .linarith only[hf,dt,d0,ii,bn,iv,cn,a0,s0,so2,q3z1x0,q3z1x1,q4z1x0,q10z2,q11z1]
           .linarith only[hf,dt,ii,bn,iv,cn,a0,s0,so2,q3z1x0,q3z1x1,q4z1x0,q4z1x2,q10z2,q11z2]
           .rcases posY with q12z0|q12z1|q12z2
            .rcases av1 with q13z0|q13z1
             .rcases ugX Lq (1) with q14z0|q14z1
              .linarith only[hf,dt,bn,iv,so,an,cn,eqL,q3z1x0,q3z1x1,q4z1x0,q10z2,q12z0,q13z0,q14z0]
              .rcases ugX w (19) with q15z0|q15z1
               .linarith only[hf,dt,ii,an,cn,eqL,q3z1x0,q3z1x1,q4z1x0,q10z2,q12z0,q13z0,q14z1,q15z0]
               .rcases ugX Lq (2) with q16z0|q16z1
                .rcases ugX i (0) with q17z0|q17z1
                 .rcases ugX A (0) with q18z0|q18z1
                  .linarith only[hf,bn,vn,so,a1,eqC,c1,eqL,q4z1x0,q9z0,q15z1,q16z0,q17z0,q18z0]
                  .linarith only[hf,bn,so,cn,eqL,q3z1x1,q10z2,q12z0,q15z1,q16z0,q17z0,q18z1]
                 .rcases ugX k (8) with q18z0|q18z1
                  .linarith only[hf,bn,vn,iv,so,q15z1,q18z0]
                  .linarith only[hf,dt,cn,a1,c1,eqL,q3z1x1,q4z1x0,q10z2,q12z0,q13z0,q16z0,q17z1,q18z1]
                .rcases ugX w (21) with q17z0|q17z1
                 .linarith only[hf,dt,ii,an,cn,eqL,q3z1x0,q3z1x1,q4z1x0,q10z2,q12z0,q13z0,q16z1,q17z0]
                 .rcases ugX i (0) with q18z0|q18z1
                  .rcases ugX R (5) with q20z0|q20z1
                   .linarith only[hf,d0,eu,eqC,c1,er0,s0,q3z1x0,q4z1x0,q4z1x2,q9z0,q10z2,q11z3,q17z1,q18z0,q20z0]
                   .rcases ugX A (1) with q21z0|q21z1
                    .linarith only[hf,ii,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q9z0,q10z2,q12z0,q13z0,q16z1,q20z1,q21z0]
                    .linarith only[hf,a0,eqC,c1,eqL,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z2,q12z0,q13z0,q16z1,q18z0,q21z1]
                  .rcases ugX R (5) with q19z0|q19z1
                   .rcases ugX A (0) with q20z0|q20z1
                    .linarith only[hf,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q5z1,q9z0,q10z2,q12z0,q13z0,q16z1,q18z1,q20z0]
                    .linarith only[hf,vn,iv,eu,a0,er0,q3z1x0,q4z1x0,q4z1x2,q19z0,q20z1]
                   .linarith only[hf,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z2,q12z0,q13z0,q16z1,q18z1,q19z1]
             .rcases ugX Lq (2) with q15z0|q15z1
              .rcases ugX R (5) with q16z0|q16z1
               .linarith only[hf,bn,vn,iv,eu,so,eqL,er0,q3z1x0,q4z1x0,q13z1,q15z0,q16z0]
               .rcases ugX Lq (1) with q17z0|q17z1
                .linarith only[hf,dt,ii,bn,iv,so,cn,eqL,q3z1x0,q3z1x1,q4z1x0,q10z2,q12z0,q13z1,q17z0]
                .rcases ugX R (6) with q18z0|q18z1
                 .rcases ugX i (0) with q19z0|q19z1
                  .linarith only[hf,bn,vn,eu,so,eqL,er0,q3z1x0,q4z1x0,q13z1,q15z0,q18z0,q19z0]
                  .linarith only[hf,dt,iv,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q9z0,q10z2,q12z0,q13z1,q16z1,q17z1,q19z1]
                 .linarith only[hf,dt,ii,iv,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q9z0,q10z2,q12z0,q13z1,q17z1,q18z1]
              .rcases ugX R (5) with q16z0|q16z1
               .rcases ugX i (0) with q17z0|q17z1
                .linarith only[hf,eu,eqC,c1,er0,q3z1x0,q4z1x0,q4z1x2,q9z0,q10z2,q13z1,q16z0,q17z0]
                .linarith only[hf,dt,iv,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q5z1,q9z0,q10z2,q12z0,q13z1,q15z1,q17z1]
               .linarith only[hf,dt,ii,iv,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q9z0,q10z2,q12z0,q13z1,q15z1,q16z1]
            .linarith only[hf,q3z1x0,q12z1]
            .rcases ugX w (19) with q14z0|q14z1
             .linarith only[hf,dt,bn,iv,so,an,cn,a0,q3z1x0,q3z1x1,q4z1x0,q10z2,q12z2,q14z0]
             .rcases ugX k (8) with q15z0|q15z1
              .linarith only[hf,bn,vn,eu,so,q12z2,q14z1,q15z0]
              .rcases ugX Lq (2) with q16z0|q16z1
               .rcases ugX ds (0) with q17z0|q17z1
                .linarith only[hf,dt,iv,cn,a1,c1,eqL,q3z1x1,q4z1x0,q10z2,q12z2,q15z1,q16z0,q17z0]
                .linarith only[hf,dt,bn,iv,eu,cn,a0,eqL,s0,so2,q3z1x0,q3z1x1,q4z1x0,q10z2,q12z2,q16z0,q17z1]
               .rcases ugX A (0) with q17z0|q17z1
                .linarith only[hf,dt,iv,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q5z1,q9z0,q10z2,q12z2,q16z1,q17z0]
                .rcases ugX Lq (3) with q18z0|q18z1
                 .rcases ugX A (5) with q19z0|q19z1
                  .rcases ugX S (0) with q20z0|q20z1
                   .rcases ugX R (7) with q21z0|q21z1
                    .rcases ugX ds (0) with q22z0|q22z1
                     .rcases ugX R (5) with q23z0|q23z1
                      .linarith only[hf,eu,a0,er0,q3z1x0,q4z1x0,q4z1x2,q12z2,q17z1,q23z0]
                      .linarith only[hf,iv,a1,eqC,c1,eqL,er0,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z2,q12z2,q16z1,q22z0,q23z1]
                     .linarith only[hf,iv,a1,c1,eqL,er0,q3z1x1,q4z1x0,q10z2,q11z3,q12z2,q16z1,q17z1,q20z0,q21z0,q22z1]
                    .linarith only[hf,iv,a1,eqC,c1,eqL,er0,s1,q3z1x1,q4z1x0,q9z0,q10z2,q12z2,q16z1,q19z0,q20z0,q21z1]
                   .linarith only[hf,iv,a1,eqC,c1,eqL,s0,q3z1x1,q4z1x0,q9z0,q10z2,q11z3,q12z2,q16z1,q19z0,q20z1]
                  .linarith only[hf,bn,iv,cn,a0,eqL,s0,so2,q3z1x0,q3z1x1,q4z1x0,q10z2,q11z3,q12z2,q18z0,q19z1]
                 .linarith only[hf,bn,iv,so,a1,eqC,c1,eqL,s0,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z2,q11z3,q12z2,q18z1]
         .linarith only[hf,dt,ii,bn,iv,so,a0,eqG,eqC,s0,so2,zlo,q3z1x1,q4z1x0,q4z1x2,q8z0,q9z1]
        .linarith only[hf,dt,bn,so,eqG,c1,eqL,s0,so2,zlo,q3z1x1,q4z1x1,q7z0,q8z1]
       .rcases posV with q8z0|q8z1
        .linarith only[hf,dt,ii,bn,a1,c1,eqL,s0,so2,zlo,q3z1x1,q4z1x0,q4z1x1,q4z1x2,q7z1,q8z0]
        .linarith only[hf,dt,bn,iv,a0,c1,eqL,s0,so2,zlo,q3z1x1,q4z1x0,q4z1x1,q4z1x2,q7z1,q8z1]
set_option maxHeartbeats 160000000 in
theorem hotPay78 {i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H)
 (m:Moving77 i b v k r e w a g ds)
 (hs:0<g -> r+i<w -> ds=0 -> 2*r-w+e-a<0 -> 3*e+v-2*i<=1 -> 5*(8*k-4*w+a+e)+35*e-25-21*i<=H):
  0<=148715*i-43068*b-118363*v+59555*k+37036*r+44888*e-43855*w+3969*(a-a%2)+14078*c-15305*g+122444*D+1534*H-200000*db-53941*ds:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain ⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have nlo:2*N<=D:=by clear * - ii; dsimp only[N];omega
 have nhi:D<=2*N+1:=by clear * - ii; dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear * - ii; dsimp only[A];omega
 have a0:2*A<=a:=by clear * - ii; dsimp only[A];omega
 have a1:a<=2*A+1:=by clear * - ii; dsimp only[A];omega
 have eqG:g=16*G:=by clear * - gd;dsimp only[G];omega
 have eqC:c=32*C:=by clear * - hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear * - hc;clear * - hc;omega
 have c1:g<=c+16:=by clear * - hc;clear * - hc;omega
 have eqL:k-r+w=8*Lq:=by clear * - km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear * - ii; dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear * - ii; dsimp only[B];omega
 have er0:r-e=2*R:=by clear * - er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear * - ii; dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear * - ii; dsimp only[S];omega
 have dlow:2*B-Lq<=D:=by
  clear * - loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear * - pos an
  by_cases dp:0<ds
  .have ht:=(pos dp).2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear * - pos kn
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have so2:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear * - pos so
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have posV:ds=0\/v=0:=by
  clear * - pos d0
  by_cases dp:0<ds
  .exact Or.inr (pos dp).1
  .exact Or.inl (by omega)
 have posY:ds=0\/g=0\/e=i:=by
  clear * - pos gn d0
  by_cases dp:0<ds
  .by_cases gp:0<g
   .exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   .exact Or.inr (Or.inl (by omega))
  .exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear * - pos d0
  by_cases dp:0<ds
  .have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  .exact Or.inl (by omega)
 have src1:g=0\/i=0\/e=1:=by clear * - src ii iv vn gn;omega
 have av1:v=0\/a=1:=by clear * - av vn iv ii;omega
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear * - gn gd;clear * - gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear * - gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  .omega
  .omega
 have zlo:0<=Zh:=by clear * - en;dsimp only[Zh];split<;>omega
 have zhi:Zh<=e:=by clear * - en;dsimp only[Zh];split<;>omega
 have matchZ:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear * - gl;dsimp only[Zh];split<;>omega
 have zz:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear * - parts ii iv vn eqL gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  .refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   .obtain ⟨vr,vl,vn⟩:=three hv;omega
   .omega
  .omega
 have gp:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  .exact .inl gz
  .exact .inr (.inl ⟨q,by omega,t,u⟩)
  .dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  .exact .inr (.inr (.inr ⟨q,s,t⟩))
 have ax1:1 <= i \/ k<=13\/15<=k\/r<=10\/12<=r\/w<=20\/22<=w\/1<=a\/g<=15\/17<=g\/40<=H:=by clear * - ii an one;omega
 have ax2:1 <= i \/ k<=13\/15<=k\/r<=11\/13<=r\/w<=21\/23<=w\/a<=1\/3<=a\/g<=15\/17<=g\/30<=H:=by clear * - ii two;omega
 have ax3:g=0 \/ w<=r+i \/ 1<=ds \/ 0<=2*r-w+e-a \/ 2<=3*e+v-2*i \/ 5*(8*k-4*w+a+e)+35*e-25-21*i<=H:=by
  clear * - hs d0 gn
  omega
 rw[eqA] at dt ⊢
 change 0<=148715*i-43068*b-118363*v+59555*k+37036*r+44888*e-43855*w+3969*(2*A)+14078*c-15305*g+122444*D+1534*H-200000*db-53941*ds
 by_contra! hn
 have hf:148715*i-43068*b-118363*v+59555*k+37036*r+44888*e-43855*w+3969*(2*A)+14078*c-15305*g+122444*D+1534*H-200000*db-53941*ds<= -1:=by clear * - hn;omega
 rcases raw with q0z0|⟨q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q0z1x6⟩
 .rcases zz with q1z0|⟨q1z1x0,q1z1x1,q1z1x2,q1z1x3⟩
  .rcases gp with q2z0|⟨q2z1x0,q2z1x1,q2z1x2,q2z1x3⟩|⟨q2z2x0,q2z2x1,q2z2x2,q2z2x3⟩|⟨q2z3x0,q2z3x1,q2z3x2⟩
   .linarith only[q1z0,q2z0]
   .rcases high with q3z0|⟨q3z1x0,q3z1x1,q3z1x2⟩
    .linarith only[hf,ii,bi,vn,en,c1,b1,s0,dlow,hp,dt,d0,so2,q0z0,q1z0,q2z1x0,q3z0]
    .rcases ax3 with q4z0|q4z1|q4z2|q4z3|q4z4|q4z5
     .linarith only[q1z0,q4z0]
     .linarith only[hf,bi,bn,vn,en,c1,b1,s0,dlow,hp,dt,d0,so2,q0z0,q1z0,q2z1x0,q4z1]
     .rcases ugX B (1) with q5z0|q5z1
      .rcases ugX S (0) with q6z0|q6z1
       .rcases sh with q7z0|q7z1|q7z2|q7z3
        .linarith only[q4z2,q7z0]
        .linarith only[hf,bi,bn,vn,en,c1,a1,b1,dlow,hp,af,so2,q0z0,q1z0,q3z1x0,q4z2,q6z0,q7z1]
        .linarith only[hf,bi,bn,vn,en,eqL,c1,a1,b1,dlow,hp,so2,q0z0,q1z0,q3z1x0,q4z2,q5z0,q6z0,q7z2]
        .rcases ugX Lq (2) with q8z0|q8z1
         .linarith only[hf,bi,bn,vn,en,eqL,c1,b1,dlow,hp,dt,af,so2,q0z0,q1z0,q3z1x0,q4z2,q6z0,q8z0]
         .rcases av1 with q9z0|q9z1
          .rcases size with q10z0|q10z1|⟨q10z2x0,q10z2x1⟩
           .linarith only[q1z0,q10z0]
           .rcases ugX k (14) with q11z0|q11z1
            .linarith only[hf,en,cn,eqL,a1,b1,dlow,hp,so2,q0z0,q2z1x0,q3z1x0,q4z2,q6z0,q7z3,q8z1,q9z0,q10z1,q11z0]
            .linarith only[hf,ii,bi,en,cn,eqL,a1,b1,s1,dlow,hp,q0z0,q3z1x0,q5z0,q6z0,q7z3,q9z0,q10z1,q11z1]
           .linarith only[hf,ii,bi,en,eqL,a1,b1,dlow,hp,af,so2,q0z0,q3z1x0,q4z2,q5z0,q6z0,q9z0,q10z2x0,q10z2x1]
          .linarith only[dt,a0,q4z2,q9z1]
       .rcases sh with q7z0|q7z1|q7z2|q7z3
        .linarith only[q4z2,q7z0]
        .linarith only[hf,ii,bi,vn,en,c1,a0,b1,s0,dlow,hp,dt,so2,q0z0,q1z0,q3z1x0,q6z1,q7z1]
        .linarith only[hf,ii,bi,vn,en,eqL,c1,a1,b1,s0,dlow,hp,so2,q0z0,q1z0,q3z1x0,q5z0,q6z1,q7z2]
        .linarith only[hf,ii,bi,vn,en,c1,a0,b1,s0,dlow,hp,dt,so2,q0z0,q1z0,q3z1x0,q6z1,q7z3]
      .linarith only[hf,ii,bi,iv,en,eqL,c1,a1,b1,s0,dlow,hp,so2,q0z0,q2z1x0,q3z1x0,q3z1x2,q4z2,q5z1]
     .rcases ugX B (0) with q5z0|q5z1
      .linarith only[hf,ii,bi,vn,en,an,eqL,c1,b1,s0,dlow,hp,dt,d0,so2,q0z0,q1z0,q3z1x0,q5z0]
      .rcases av1 with q6z0|q6z1
       .rcases size with q7z0|q7z1|⟨q7z2x0,q7z2x1⟩
        .linarith only[q7z0,q1z0]
        .rcases ugX D (-1) with q8z0|q8z1
         .linarith only[hf,ii,bi,eu,cn,eqL,s0,dlow,hp,dt,af,q0z0,q2z1x0,q3z1x0,q4z3,q5z1,q6z0,q7z1,q8z0]
         .linarith only[hf,ii,bi,en,so,cn,a1,s0,hp,so2,q0z0,q2z1x0,q3z1x0,q4z3,q6z0,q7z1,q8z1]
        .linarith only[hf,ii,bi,en,so,a1,b1,s0,dlow,hp,so2,q0z0,q2z1x0,q3z1x0,q4z3,q6z0,q7z2x0,q7z2x1]
       .linarith only[hf,ii,bi,iv,en,eqL,c1,b0,s0,dlow,hp,dt,af,so2,q0z0,q2z1x0,q3z1x0,q5z1,q6z1]
     .rcases av1 with q5z0|q5z1
      .rcases ugX e (0) with q6z0|q6z1
       .linarith only[q4z4,ii,q5z0,q6z0]
       .rcases ugX B (0) with q7z0|q7z1
        .linarith only[hf,ii,bi,eqL,c1,b1,s0,dlow,hp,dt,d0,so2,q0z0,q1z0,q2z1x0,q5z0,q6z1,q7z0]
        .rcases size with q8z0|q8z1|⟨q8z2x0,q8z2x1⟩
         .linarith only[q1z0,q8z0]
         .rcases ugX R (7) with q9z0|q9z1
          .linarith only[q2z1x0,q1z0,eu,er0,q9z0]
          .rcases ugX k (13) with q10z0|q10z1
           .linarith only[hf,bn,er0,cn,eqL,a1,s0,dlow,hp,d0,so2,q0z0,q3z1x0,q3z1x2,q5z0,q6z1,q7z1,q8z1,q9z1,q10z0]
           .linarith only[hf,ii,bi,er0,cn,eqL,a1,s0,dlow,hp,so2,q0z0,q3z1x0,q3z1x2,q5z0,q6z1,q7z1,q8z1,q9z1,q10z1]
         .linarith only[hf,ii,bi,a1,b1,s0,dlow,hp,d0,so2,q0z0,q2z1x0,q3z1x0,q3z1x2,q5z0,q6z1,q8z2x0,q8z2x1]
      .linarith only[hf,ii,bi,iv,cn,a1,b1,s0,dlow,hp,d0,so2,q0z0,q1z0,q2z1x0,q3z1x0,q4z4,q5z1]
     .rcases src1 with q5z0|q5z1|q5z2
      .linarith only[q1z0,q5z0]
      .rcases ugX B (0) with q6z0|q6z1
       .linarith only[hf,bi,vn,en,eqL,c1,b1,s0,dlow,hp,dt,d0,so2,q0z0,q1z0,q2z1x0,q5z1,q6z0]
       .rcases size with q7z0|q7z1|⟨q7z2x0,q7z2x1⟩
        .linarith only[q1z0,q7z0]
        .rcases ugX D (-1) with q8z0|q8z1
         .rcases av1 with q9z0|q9z1
          .linarith only[hf,bi,en,cn,eqL,a1,s0,dlow,so2,q0z0,q2z1x0,q3z1x0,q3z1x2,q4z5,q5z1,q6z1,q7z1,q8z0,q9z0]
          .linarith only[hf,bi,iv,en,cn,eqL,s0,dlow,dt,af,q0z0,q2z1x0,q3z1x0,q4z5,q5z1,q6z1,q7z1,q8z0,q9z1]
         .linarith only[hf,bn,vn,en,so,cn,a1,s0,so2,q0z0,q2z1x0,q3z1x0,q3z1x2,q4z5,q5z1,q7z1,q8z1]
        .linarith only[hf,bn,vn,en,so,a1,b1,s0,dlow,so2,q0z0,q2z1x0,q3z1x0,q3z1x2,q4z5,q5z1,q7z2x0,q7z2x1]
      .rcases ugX Lq (2) with q6z0|q6z1
       .linarith only[hf,bn,vn,so,eqL,c1,a1,b1,s0,dlow,hp,so2,q0z0,q1z0,q2z1x0,q3z1x0,q4z5,q5z2,q6z0]
       .linarith only[hf,vn,iv,so,eqL,c1,a1,b1,s0,dlow,hp,so2,q0z0,q2z1x0,q3z1x0,q3z1x2,q4z5,q5z2,q6z1]
   .rcases q2z2x3 with q3z0|q3z1
    .linarith only[hf,ii,bi,vn,en,rn,so,an,c1,nlo,s0,hp,dt,so2,q0z0,q1z0,q2z2x0,q3z0]
    .rcases ugX N (0) with q4z0|q4z1
     .linarith only[hf,ii,bi,vn,en,so,c1,nlo,s0,hp,dt,so2,q0z0,q1z0,q2z2x0,q3z1,q4z0]
     .rcases size with q5z0|q5z1|⟨q5z2x0,q5z2x1⟩
      .linarith only[q1z0,q5z0]
      .linarith only[hf,ii,bi,en,rn,kn,so,cn,nlo,s0,hp,dt,so2,q0z0,q2z2x0,q4z1,q5z1]
      .linarith only[hf,ii,bi,en,rn,kn,so,nlo,s0,hp,dt,so2,q0z0,q2z2x0,q3z1,q5z2x0,q5z2x1]
   .rcases ugX B (0) with q3z0|q3z1
    .linarith only[hf,ii,bi,vn,en,so,an,eqL,c1,b1,s0,dlow,hp,dt,so2,q0z0,q1z0,q2z3x0,q3z0]
    .rcases size with q4z0|q4z1|⟨q4z2x0,q4z2x1⟩
     .linarith only[q1z0,q4z0]
     .rcases ugX Lq (2) with q5z0|q5z1
      .rcases ugX r (12) with q6z0|q6z1
       .linarith only[q6z0,vn,an,so,q2z3x0,q1z0,eqL,iv,bn,q5z0]
       .rcases ugX R (6) with q7z0|q7z1
        .linarith only[hf,ii,bi,vn,er0,cn,eqL,s0,dlow,hp,dt,d0,so2,q0z0,q3z1,q4z1,q5z0,q6z1,q7z0]
        .rcases ugX A (0) with q8z0|q8z1
         .linarith only[hf,ii,bi,en,er0,cn,eqL,a1,s0,dlow,hp,d0,so2,q0z0,q2z3x0,q3z1,q4z1,q5z0,q7z1,q8z0]
         .linarith only[hf,ii,bi,vn,en,er0,cn,eqL,s0,dlow,hp,d0,so2,q0z0,q3z1,q4z1,q5z0,q7z1,q8z1]
      .rcases vz with q6z0|q6z1|q6z2
       .rcases src1 with q7z0|q7z1|q7z2
        .linarith only[q1z0,q7z0]
        .rcases sh with q8z0|q8z1|q8z2|q8z3
         .rcases ax3 with q9z0|q9z1|q9z2|q9z3|q9z4|q9z5
          .linarith only[q1z0,q9z0]
          .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z1]
          .linarith only[q8z0,q9z2]
          .rcases ax1 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5|q10z6|q10z7|q10z8|q10z9|q10z10
           .linarith only[q7z1,q10z0]
           .linarith only[q9z3,q10z1,q4z1,vn,q2z3x0,q2z3x2,q5z1,q2z3x1,eqL,q7z1]
           .rcases ugX w (21) with q11z0|q11z1
            .linarith only[hf,bi,en,an,cn,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q6z0,q7z1,q8z0,q10z2,q11z0]
            .linarith only[hf,bi,en,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q6z0,q7z1,q8z0,q9z3,q10z2,q11z1]
           .linarith only[an,q10z3,q7z1,q1z0,vn,q2z3x1,q2z3x0]
           .rcases ax2 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5|q11z6|q11z7|q11z8|q11z9|q11z10|q11z11
            .linarith only[q7z1,q11z0]
            .linarith only[q4z1,q5z1,q10z4,q2z3x2,q7z1,eqL,q11z1,en]
            .linarith only[hf,bi,en,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q6z0,q7z1,q8z0,q9z3,q10z4,q11z2]
            .linarith only[q11z3,q10z4]
            .rcases ugX A (1) with q12z0|q12z1
             .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q11z4,q12z0]
             .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z3,q11z4,q12z1]
            .linarith only[hf,bi,en,cn,eqL,b1,dlow,hp,dt,q0z0,q4z1,q5z1,q6z0,q7z1,q8z0,q10z4,q11z5]
            .rcases ugX A (1) with q12z0|q12z1
             .linarith only[en,a1,q7z1,q2z3x2,q4z1,q2z3x0,q11z6,q12z0]
             .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z3,q11z6,q12z1]
            .linarith only[hf,bi,en,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q10z4,q11z7]
            .rcases ugX w (22) with q12z0|q12z1
             .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q11z8,q12z0]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[a1,q2z3x2,q7z1,q4z1,q2z3x0,q12z1,en,q13z0]
              .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z3,q12z1,q13z1]
            .linarith only[q1z0,q11z9]
            .linarith only[q4z1,q11z10]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[eqL,q7z1,q2z3x2,q10z4,en,q4z1,q5z1,q12z0]
             .rcases ugX A (0) with q13z0|q13z1
              .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q10z4,q11z11,q13z0]
              .linarith only[hf,bi,cn,eqL,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z3,q10z4,q11z11,q12z1,q13z1]
           .linarith only[hf,bi,en,an,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q10z5]
           .rcases ax2 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5|q11z6|q11z7|q11z8|q11z9|q11z10|q11z11
            .linarith only[q11z0,q7z1]
            .linarith only[q4z1,q7z1,q2z3x2,q5z1,q9z3,q2z3x0,q10z6,eqL,q11z1]
            .linarith only[hf,bi,en,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q6z0,q7z1,q8z0,q9z3,q10z6,q11z2]
            .linarith only[q10z6,q11z3,q2z3x0,q4z1,q7z1,q2z3x2,q9z3]
            .rcases ugX A (1) with q12z0|q12z1
             .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q11z4,q12z0]
             .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z3,q11z4,q12z1]
            .linarith only[q11z5,q10z6]
            .rcases ugX A (1) with q12z0|q12z1
             .linarith only[q12z0,en,q2z3x2,q4z1,q7z1,q11z6,q2z3x0,a1]
             .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z3,q11z6,q12z1]
            .linarith only[q10z6,q4z1,q2z3x0,q7z1,q11z7,q9z3,q2z3x2]
            .rcases ugX w (22) with q12z0|q12z1
             .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q11z8,q12z0]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[q13z0,q2z3x2,q4z1,q7z1,q2z3x0,q12z1,a1,en]
              .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z3,q12z1,q13z1]
            .linarith only[q1z0,q11z9]
            .linarith only[q4z1,q11z10]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[q9z3,q10z6,q5z1,q2z3x0,q12z0,q4z1,q2z3x2,eqL,q7z1]
             .rcases ugX A (0) with q13z0|q13z1
              .linarith only[q4z1,q13z0,q2z3x2,q2z3x0,q10z6,q9z3,a1,q7z1]
              .linarith only[hf,bi,cn,eqL,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z3,q10z6,q11z11,q12z1,q13z1]
           .rcases ugX R (5) with q11z0|q11z1
            .linarith only[q11z0,q1z0,er0,q2z3x2,q7z1,q10z7,eu,q2z3x0]
            .rcases ax2 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10|q12z11
             .linarith only[q7z1,q12z0]
             .linarith only[en,q12z1,q7z1,er0,q4z1,q2z3x2,eqL,q5z1,q11z1]
             .linarith only[hf,bi,en,er0,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q6z0,q7z1,q8z0,q9z3,q11z1,q12z2]
             .linarith only[q10z7,q2z3x0,q12z3,q1z0,q9z3,q2z3x2,q7z1]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q12z4,q13z0]
              .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z3,q12z4,q13z1]
             .linarith only[hf,bi,en,er0,cn,eqL,b1,dlow,hp,dt,q0z0,q4z1,q5z1,q6z0,q7z1,q8z0,q11z1,q12z5]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[q13z0,q4z1,en,q2z3x2,q2z3x0,q12z6,q7z1,a1]
              .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z3,q11z1,q12z6,q13z1]
             .linarith only[hf,bi,en,er0,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q11z1,q12z7]
             .rcases ugX r (12) with q13z0|q13z1
              .linarith only[q2z3x0,q7z1,q13z0,q2z3x2,q1z0,q12z8,en]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q13z1,q14z0]
               .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z3,q13z1,q14z1]
             .linarith only[q12z9,q1z0]
             .linarith only[q12z10,q4z1]
             .rcases ugX A (0) with q13z0|q13z1
              .linarith only[hf,bi,en,er0,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q11z1,q12z11,q13z0]
              .linarith only[hf,bi,en,er0,cn,eqL,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z3,q11z1,q12z11,q13z1]
           .linarith only[q10z8,q1z0]
           .linarith only[q10z9,q4z1]
           .rcases ugX k (13) with q11z0|q11z1
            .linarith only[q5z1,q2z3x0,vn,q7z1,eqL,q2z3x2,q2z3x1,q4z1,q9z3,q11z0]
            .rcases ugX w (21) with q12z0|q12z1
             .linarith only[hf,bi,en,an,cn,b1,dlow,dt,q0z0,q2z3x0,q4z1,q6z0,q7z1,q8z0,q10z10,q11z1,q12z0]
             .linarith only[hf,bi,en,cn,a1,b1,dlow,q0z0,q2z3x0,q4z1,q6z0,q7z1,q8z0,q9z3,q10z10,q11z1,q12z1]
          .rcases ax1 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5|q10z6|q10z7|q10z8|q10z9|q10z10
           .linarith only[q7z1,q10z0]
           .linarith only[q2z3x2,vn,q5z1,q10z1,q4z1,eqL,q9z4,q2z3x1,q7z1]
           .linarith only[hf,bi,cn,b1,dlow,hp,dt,q0z0,q2z3x1,q2z3x2,q4z1,q6z0,q7z1,q8z0,q9z4,q10z2]
           .linarith only[q2z3x1,vn,an,q1z0,q7z1,q2z3x0,q10z3]
           .rcases ax2 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5|q11z6|q11z7|q11z8|q11z9|q11z10|q11z11
            .linarith only[q11z0,q7z1]
            .linarith only[q10z4,q5z1,q4z1,q6z0,q11z1,q2z3x2,q9z4,q7z1,eqL]
            .linarith only[hf,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z0,q9z4,q10z4,q11z2]
            .linarith only[q10z4,q11z3]
            .rcases ugX e (0) with q12z0|q12z1
             .linarith only[q9z4,q6z0,ii,q12z0]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q11z4,q4z1,q12z1,q7z1,q2z3x2,q5z1,eqL,q13z0]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q11z4,q12z1,q15z0]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q8z0,q12z1,q13z1,q14z0,q15z1,q16z0]
                 .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q8z0,q12z1,q16z1]
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z0,q11z4,q12z1,q14z1]
            .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z4,q10z4,q11z5]
            .rcases ugX e (0) with q12z0|q12z1
             .linarith only[q6z0,q12z0,q9z4,ii]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q12z1,eqL,q11z6,q7z1,q5z1,q2z3x2,q4z1,q13z0]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[q7z1,q4z1,a1,q11z6,q12z1,q2z3x0,q2z3x2,q15z0]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q8z0,q12z1,q13z1,q14z0,q15z1,q16z0]
                 .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q8z0,q12z1,q16z1]
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z0,q11z6,q12z1,q14z1]
            .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z4,q10z4,q11z7]
            .rcases ugX e (0) with q12z0|q12z1
             .linarith only[q12z0,q6z0,q9z4,ii]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[eqL,q2z3x0,q2z3x2,q12z1,q13z0,q5z1,q7z1,q4z1,q11z8]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX r (12) with q15z0|q15z1
                .linarith only[q2z3x0,q2z3x2,q11z8,q15z0,q1z0,q12z1,q7z1]
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q12z1,q15z1,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q8z0,q12z1,q13z1,q14z0,q16z1,q17z0]
                  .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q8z0,q12z1,q17z1]
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z0,q11z8,q12z1,q14z1]
            .linarith only[q11z9,q1z0]
            .linarith only[q11z10,q4z1]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[q6z0,eqL,q12z0,q4z1,q9z4,q2z3x2,q7z1,q5z1,q10z4]
             .linarith only[hf,bi,cn,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z0,q9z4,q10z4,q11z11,q12z1]
           .linarith only[hf,bi,an,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q9z4,q10z5]
           .rcases ax2 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5|q11z6|q11z7|q11z8|q11z9|q11z10|q11z11
            .linarith only[q11z0,q7z1]
            .linarith only[q9z4,q11z1,q10z6,q6z0,q2z3x2,q5z1,eqL,q7z1,q4z1]
            .linarith only[hf,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z0,q9z4,q10z6,q11z2]
            .linarith only[q11z3,q2z3x2,q7z1,q9z4,q4z1,q10z6,q6z0]
            .rcases ugX e (0) with q12z0|q12z1
             .linarith only[q6z0,q9z4,q12z0,ii]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[eqL,q12z1,q13z0,q7z1,q11z4,q5z1,q4z1,q2z3x2]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q11z4,q12z1,q15z0]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q8z0,q12z1,q13z1,q14z0,q15z1,q16z0]
                 .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q8z0,q12z1,q16z1]
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z0,q11z4,q12z1,q14z1]
            .linarith only[q11z5,q10z6]
            .rcases ugX e (0) with q12z0|q12z1
             .linarith only[ii,q6z0,q9z4,q12z0]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q2z3x2,q5z1,q13z0,q11z6,q7z1,q12z1,q4z1,eqL]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[q2z3x2,q7z1,q12z1,q2z3x0,q11z6,q15z0,a1,q4z1]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q8z0,q12z1,q13z1,q14z0,q15z1,q16z0]
                 .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q8z0,q12z1,q16z1]
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z0,q11z6,q12z1,q14z1]
            .linarith only[q6z0,q7z1,q9z4,q11z7,q2z3x2,q2z3x0,q10z6,q4z1]
            .rcases ugX e (0) with q12z0|q12z1
             .linarith only[q9z4,q6z0,q12z0,ii]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q7z1,q13z0,q4z1,q2z3x2,eqL,q5z1,q12z1,q2z3x0,q11z8]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX r (12) with q15z0|q15z1
                .linarith only[q2z3x0,q1z0,q7z1,q2z3x2,q15z0,q12z1,q11z8]
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q12z1,q15z1,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q8z0,q12z1,q13z1,q14z0,q16z1,q17z0]
                  .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q8z0,q12z1,q17z1]
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z0,q11z8,q12z1,q14z1]
            .linarith only[q11z9,q1z0]
            .linarith only[q11z10,q4z1]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[q10z6,q4z1,eqL,q6z0,q7z1,q12z0,q9z4,q5z1,q2z3x2]
             .rcases ugX r (11) with q13z0|q13z1
              .linarith only[q9z4,q4z1,q7z1,q13z0,q10z6,q6z0,q2z3x2]
              .linarith only[hf,bi,cn,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z0,q9z4,q11z11,q12z1,q13z1]
           .rcases ugX k (13) with q11z0|q11z1
            .linarith only[q11z0,q2z3x0,q9z4,q4z1,q7z1,eqL,q5z1,q2z3x2,q6z0,q10z7]
            .rcases ugX B (1) with q12z0|q12z1
             .rcases ugX e (0) with q13z0|q13z1
              .linarith only[q6z0,q13z0,q9z4,ii]
              .rcases ugX R (5) with q14z0|q14z1
               .linarith only[q10z7,eqL,eu,q11z1,q12z0,q14z0,er0,q2z3x0,b1,q1z0]
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z0,q13z1,q14z1,q15z0]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q8z0,q11z1,q12z0,q13z1,q15z1,q16z0]
                 .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q8z0,q13z1,q16z1]
             .linarith only[hf,bi,cn,eqL,a1,b0,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z0,q9z4,q10z7,q12z1]
           .linarith only[q1z0,q10z8]
           .linarith only[q10z9,q4z1]
           .rcases ugX k (13) with q11z0|q11z1
            .linarith only[q7z1,q2z3x1,q11z0,q5z1,eqL,vn,q9z4,q2z3x2,q4z1]
            .linarith only[hf,bi,cn,b1,dlow,dt,q0z0,q2z3x1,q2z3x2,q4z1,q6z0,q7z1,q8z0,q9z4,q10z10,q11z1]
          .rcases ugX R (5) with q10z0|q10z1
           .linarith only[hf,bi,er0,cn,eqL,b1,dlow,dt,q0z0,q2z3x0,q2z3x1,q2z3x2,q4z1,q5z1,q6z0,q7z1,q8z0,q9z5,q10z0]
           .rcases ugX k (13) with q11z0|q11z1
            .linarith only[q10z1,en,q2z3x2,eqL,q5z1,q4z1,er0,q7z1,q11z0]
            .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q8z0,q9z5,q11z1]
         .linarith only[hf,bi,en,cn,eqL,b1,s0,dlow,hp,dt,af,so2,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z1]
         .linarith only[hf,bi,en,so,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z2]
         .rcases ax3 with q9z0|q9z1|q9z2|q9z3|q9z4|q9z5
          .linarith only[q1z0,q9z0]
          .linarith only[hf,bi,en,cn,eqL,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z1]
          .rcases ugX S (0) with q10z0|q10z1
           .rcases ugX r (16) with q11z0|q11z1
            .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z2,q10z0,q11z0]
            .rcases ugX k (15) with q12z0|q12z1
             .linarith only[hf,bi,en,cn,a1,b1,dlow,hp,so2,q0z0,q2z3x0,q4z1,q6z0,q7z1,q9z2,q10z0,q11z1,q12z0]
             .linarith only[hf,bi,en,cn,a1,b1,s1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q10z0,q11z1,q12z1]
           .linarith only[hf,bi,en,cn,eqL,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q10z1]
          .rcases ax1 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5|q10z6|q10z7|q10z8|q10z9|q10z10
           .linarith only[q7z1,q10z0]
           .linarith only[q9z3,q2z3x2,q5z1,q10z1,vn,q2z3x1,eqL,q4z1,q2z3x0,q7z1]
           .rcases ugX B (1) with q11z0|q11z1
            .rcases ugX S (0) with q12z0|q12z1
             .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q6z0,q7z1,q8z3,q9z3,q10z2,q11z0,q12z0]
             .linarith only[hf,bi,en,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q12z1]
            .linarith only[hf,bi,an,cn,eqL,b0,s0,dlow,hp,dt,q0z0,q2z3x0,q2z3x1,q4z1,q6z0,q7z1,q8z3,q9z3,q11z1]
           .linarith only[q2z3x1,q1z0,an,q2z3x0,vn,q10z3,q7z1]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ax2 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10|q12z11
             .linarith only[q12z0,q7z1]
             .linarith only[q2z3x2,q10z4,eqL,q12z1,en,q5z1,q7z1,q4z1]
             .linarith only[hf,bi,en,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q6z0,q7z1,q9z3,q10z4,q11z0,q12z2]
             .linarith only[q12z3,q10z4]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q12z4,q13z0]
              .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z0,q12z4,q13z1]
             .linarith only[hf,bi,en,cn,eqL,b1,dlow,hp,dt,q0z0,q4z1,q5z1,q6z0,q7z1,q10z4,q11z0,q12z5]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[a1,q2z3x2,q2z3x0,q12z6,q7z1,q13z0,q4z1,en]
              .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z0,q12z6,q13z1]
             .linarith only[hf,bi,en,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q10z4,q11z0,q12z7]
             .rcases ugX w (22) with q13z0|q13z1
              .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q12z8,q13z0]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[q7z1,q14z0,q2z3x2,en,q2z3x0,q13z1,a1,q4z1]
               .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z0,q13z1,q14z1]
             .linarith only[q1z0,q12z9]
             .linarith only[q12z10,q4z1]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q5z1,en,q2z3x2,q7z1,eqL,q4z1,q10z4,q13z0]
              .rcases ugX A (0) with q14z0|q14z1
               .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q10z4,q11z0,q12z11,q14z0]
               .linarith only[hf,bi,cn,eqL,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q10z4,q11z0,q12z11,q13z1,q14z1]
            .linarith only[q1z0,q11z1]
            .rcases ax2 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10|q12z11
             .linarith only[q7z1,q12z0]
             .linarith only[en,q7z1,q4z1,q10z4,q2z3x2,q5z1,q12z1,eqL]
             .rcases ugX Lq (3) with q13z0|q13z1
              .rcases ugX S (0) with q14z0|q14z1
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q6z0,q7z1,q8z3,q9z3,q11z2,q12z2,q13z0,q14z0]
               .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q14z1]
              .linarith only[hf,bi,cn,eqL,b1,s0,dlow,hp,dt,q0z0,q2z3x0,q4z1,q6z0,q7z1,q8z3,q9z3,q10z4,q11z2,q13z1]
             .linarith only[q12z3,q10z4]
             .rcases ugX ds (0) with q13z0|q13z1
              .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z2,q12z4,q13z0]
              .rcases ugX S (0) with q14z0|q14z1
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q13z1,q14z0]
               .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q14z1]
             .linarith only[hf,bi,cn,eqL,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q10z4,q11z2,q12z5]
             .rcases ugX S (0) with q13z0|q13z1
              .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q12z6,q13z0]
              .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q13z1]
             .linarith only[hf,bi,cn,eqL,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q10z4,q11z2,q12z7]
             .rcases ugX w (22) with q13z0|q13z1
              .linarith only[hf,bi,cn,eqL,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z2,q12z8,q13z0]
              .rcases ugX S (0) with q14z0|q14z1
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q13z1,q14z0]
               .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q14z1]
             .linarith only[q12z9,q1z0]
             .linarith only[q12z10,q4z1]
             .rcases ugX ds (0) with q13z0|q13z1
              .rcases ugX A (0) with q14z0|q14z1
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q10z4,q11z2,q12z11,q13z0,q14z0]
               .linarith only[hf,bi,cn,eqL,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q10z4,q11z2,q12z11,q13z0,q14z1]
              .linarith only[hf,bi,cn,eqL,b1,s0,dlow,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q12z11,q13z1]
           .linarith only[hf,bi,en,cn,eqL,b1,s0,dlow,hp,dt,d0,af,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q10z5]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ax2 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10|q12z11
             .linarith only[q12z0,q7z1]
             .linarith only[eqL,q12z1,q7z1,q2z3x2,q5z1,q2z3x0,q10z6,q9z3,q4z1]
             .linarith only[hf,bi,en,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q6z0,q7z1,q9z3,q10z6,q11z0,q12z2]
             .linarith only[q9z3,q10z6,q2z3x0,q12z3,q7z1,q4z1,q2z3x2]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q12z4,q13z0]
              .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z0,q12z4,q13z1]
             .linarith only[q12z5,q10z6]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[q12z6,q13z0,a1,en,q2z3x2,q4z1,q7z1,q2z3x0]
              .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z0,q12z6,q13z1]
             .linarith only[q4z1,q9z3,q2z3x2,q10z6,q2z3x0,q7z1,q12z7]
             .rcases ugX w (22) with q13z0|q13z1
              .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q12z8,q13z0]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[q14z0,a1,q2z3x0,q4z1,en,q2z3x2,q7z1,q13z1]
               .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z0,q13z1,q14z1]
             .linarith only[q1z0,q12z9]
             .linarith only[q4z1,q12z10]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q10z6,q5z1,q9z3,q2z3x0,q4z1,q7z1,q2z3x2,eqL,q13z0]
              .rcases ugX A (0) with q14z0|q14z1
               .linarith only[q2z3x2,q10z6,q7z1,a1,q4z1,q9z3,q2z3x0,q14z0]
               .linarith only[hf,bi,cn,eqL,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q10z6,q11z0,q12z11,q13z1,q14z1]
            .linarith only[q1z0,q11z1]
            .rcases ax2 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10|q12z11
             .linarith only[q12z0,q7z1]
             .linarith only[q2z3x0,q7z1,q5z1,eqL,q4z1,q2z3x2,q9z3,q10z6,q12z1]
             .rcases ugX ds (0) with q13z0|q13z1
              .linarith only[hf,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q6z0,q7z1,q9z3,q10z6,q11z2,q12z2,q13z0]
              .rcases ugX S (0) with q14z0|q14z1
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q13z1,q14z0]
               .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q14z1]
             .linarith only[q12z3,q2z3x0,q4z1,q7z1,q9z3,q10z6,q2z3x2]
             .rcases ugX ds (0) with q13z0|q13z1
              .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z2,q12z4,q13z0]
              .rcases ugX S (0) with q14z0|q14z1
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q13z1,q14z0]
               .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q14z1]
             .linarith only[q10z6,q12z5]
             .rcases ugX S (0) with q13z0|q13z1
              .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q12z6,q13z0]
              .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q13z1]
             .linarith only[q10z6,q2z3x0,q4z1,q12z7,q2z3x2,q7z1,q9z3]
             .rcases ugX w (22) with q13z0|q13z1
              .linarith only[hf,bi,cn,eqL,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z2,q12z8,q13z0]
              .rcases ugX S (0) with q14z0|q14z1
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q13z1,q14z0]
               .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q14z1]
             .linarith only[q12z9,q1z0]
             .linarith only[q12z10,q4z1]
             .rcases ugX ds (0) with q13z0|q13z1
              .rcases ugX A (0) with q14z0|q14z1
               .linarith only[a1,q7z1,q14z0,q10z6,q9z3,q2z3x2,q2z3x0,q4z1]
               .linarith only[hf,bi,cn,eqL,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q10z6,q11z2,q12z11,q13z0,q14z1]
              .linarith only[hf,bi,cn,eqL,b1,s0,dlow,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q12z11,q13z1]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX R (5) with q12z0|q12z1
             .linarith only[q2z3x0,eu,q1z0,q12z0,q2z3x2,er0,q7z1,q10z7]
             .rcases ax2 with q13z0|q13z1|q13z2|q13z3|q13z4|q13z5|q13z6|q13z7|q13z8|q13z9|q13z10|q13z11
              .linarith only[q13z0,q7z1]
              .linarith only[q2z3x2,q5z1,q4z1,en,eqL,q7z1,q13z1,q12z1,er0]
              .linarith only[hf,bi,en,er0,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q6z0,q7z1,q9z3,q11z0,q12z1,q13z2]
              .linarith only[q2z3x2,q13z3,q10z7,q1z0,q2z3x0,q7z1,q9z3]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q13z4,q14z0]
               .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z0,q13z4,q14z1]
              .linarith only[hf,bi,en,er0,cn,eqL,b1,dlow,hp,dt,q0z0,q4z1,q5z1,q6z0,q7z1,q11z0,q12z1,q13z5]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[q4z1,en,q14z0,q7z1,a1,q2z3x0,q13z6,q2z3x2]
               .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z0,q12z1,q13z6,q14z1]
              .linarith only[hf,bi,en,er0,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q12z1,q13z7]
              .rcases ugX r (12) with q14z0|q14z1
               .linarith only[q2z3x0,en,q13z8,q14z0,q7z1,q2z3x2,q1z0]
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q14z1,q15z0]
                .linarith only[hf,bi,eu,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z0,q14z1,q15z1]
              .linarith only[q1z0,q13z9]
              .linarith only[q4z1,q13z10]
              .rcases ugX A (0) with q14z0|q14z1
               .linarith only[hf,bi,en,er0,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q12z1,q13z11,q14z0]
               .linarith only[hf,bi,en,er0,cn,eqL,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z0,q12z1,q13z11,q14z1]
            .linarith only[q11z1,q1z0]
            .rcases ugX w (21) with q12z0|q12z1
             .linarith only[hf,bi,cn,eqL,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q10z7,q11z2,q12z0]
             .rcases ax2 with q13z0|q13z1|q13z2|q13z3|q13z4|q13z5|q13z6|q13z7|q13z8|q13z9|q13z10|q13z11
              .linarith only[q13z0,q7z1]
              .linarith only[q12z1,q4z1,q5z1,eqL,q2z3x2,q2z3x0,q7z1,q9z3,q13z1]
              .rcases ugX ds (0) with q14z0|q14z1
               .linarith only[hf,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q6z0,q7z1,q9z3,q11z2,q12z1,q13z2,q14z0]
               .rcases ugX S (0) with q15z0|q15z1
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q14z1,q15z0]
                .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q15z1]
              .linarith only[q4z1,q9z3,q2z3x0,q13z3,q2z3x2,q12z1,q7z1]
              .rcases ugX ds (0) with q14z0|q14z1
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z2,q13z4,q14z0]
               .rcases ugX S (0) with q15z0|q15z1
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q14z1,q15z0]
                .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q15z1]
              .linarith only[q13z5,q12z1]
              .rcases ugX S (0) with q14z0|q14z1
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q13z6,q14z0]
               .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q14z1]
              .linarith only[q13z7,q2z3x2,q4z1,q9z3,q2z3x0,q12z1,q7z1]
              .rcases ugX w (22) with q14z0|q14z1
               .linarith only[hf,bi,cn,eqL,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z2,q13z8,q14z0]
               .rcases ugX S (0) with q15z0|q15z1
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q14z1,q15z0]
                .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q15z1]
              .linarith only[q13z9,q1z0]
              .linarith only[q13z10,q4z1]
              .rcases ugX ds (0) with q14z0|q14z1
               .rcases ugX A (0) with q15z0|q15z1
                .linarith only[q7z1,q12z1,a1,q2z3x2,q2z3x0,q4z1,q9z3,q15z0]
                .linarith only[hf,bi,cn,eqL,b1,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z3,q11z2,q12z1,q13z11,q14z0,q15z1]
               .linarith only[hf,bi,cn,eqL,b1,s0,dlow,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q11z2,q13z11,q14z1]
           .linarith only[q10z8,q1z0]
           .linarith only[q10z9,q4z1]
           .rcases ugX k (13) with q11z0|q11z1
            .linarith only[q4z1,q2z3x0,q2z3x1,q11z0,vn,eqL,q7z1,q5z1,q2z3x2,q9z3]
            .rcases ugX B (1) with q12z0|q12z1
             .rcases ugX ds (0) with q13z0|q13z1
              .linarith only[hf,bi,en,cn,eqL,a1,b1,dlow,dt,q0z0,q2z3x0,q4z1,q6z0,q7z1,q10z10,q11z1,q12z0,q13z0]
              .linarith only[hf,bi,en,cn,eqL,a1,b1,s0,dlow,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q8z3,q9z3,q10z10,q13z1]
             .linarith only[hf,bi,an,cn,eqL,b0,s0,dlow,dt,q0z0,q2z3x0,q2z3x1,q4z1,q6z0,q7z1,q8z3,q9z3,q10z10,q12z1]
          .rcases ax1 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5|q10z6|q10z7|q10z8|q10z9|q10z10
           .linarith only[q7z1,q10z0]
           .linarith only[q9z4,vn,q2z3x2,q4z1,q10z1,q2z3x1,eqL,q5z1,q7z1]
           .rcases posY with q11z0|q11z1|q11z2
            .linarith only[hf,bi,cn,b1,s0,dlow,hp,dt,q0z0,q2z3x2,q4z1,q6z0,q7z1,q8z3,q9z4,q10z2,q11z0]
            .linarith only[q11z1,q1z0]
            .linarith only[q11z2,q6z0,q7z1,q9z4]
           .linarith only[q1z0,an,q2z3x0,q2z3x1,q10z3,vn,q7z1]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ax2 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10|q12z11
             .linarith only[q7z1,q12z0]
             .linarith only[eqL,q5z1,q12z1,q9z4,q6z0,q2z3x2,q4z1,q7z1,q10z4]
             .linarith only[hf,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q9z4,q10z4,q11z0,q12z2]
             .linarith only[q12z3,q10z4]
             .rcases ugX e (0) with q13z0|q13z1
              .linarith only[q13z0,q6z0,ii,q9z4]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q7z1,q13z1,q12z4,q4z1,q14z0,eqL,q2z3x2,q5z1]
               .rcases ugX Lq (3) with q15z0|q15z1
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q12z4,q13z1,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q11z0,q13z1,q14z1,q15z0,q16z1,q17z0]
                  .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q11z0,q13z1,q17z1]
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q11z0,q12z4,q13z1,q15z1]
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z4,q10z4,q11z0,q12z5]
             .rcases ugX e (0) with q13z0|q13z1
              .linarith only[q13z0,q6z0,q9z4,ii]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q14z0,q5z1,q2z3x2,q7z1,q12z6,eqL,q4z1,q13z1]
               .rcases ugX Lq (3) with q15z0|q15z1
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[q12z6,q4z1,q2z3x0,q13z1,q7z1,a1,q2z3x2,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q11z0,q13z1,q14z1,q15z0,q16z1,q17z0]
                  .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q11z0,q13z1,q17z1]
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q11z0,q12z6,q13z1,q15z1]
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z4,q10z4,q11z0,q12z7]
             .rcases ugX e (0) with q13z0|q13z1
              .linarith only[q9z4,q6z0,q13z0,ii]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q2z3x2,q5z1,eqL,q4z1,q7z1,q2z3x0,q12z8,q13z1,q14z0]
               .rcases ugX Lq (3) with q15z0|q15z1
                .rcases ugX r (12) with q16z0|q16z1
                 .linarith only[q12z8,q13z1,q7z1,q2z3x0,q1z0,q2z3x2,q16z0]
                 .rcases ugX A (1) with q17z0|q17z1
                  .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q13z1,q16z1,q17z0]
                  .rcases ugX R (6) with q18z0|q18z1
                   .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q11z0,q13z1,q14z1,q15z0,q17z1,q18z0]
                   .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q11z0,q13z1,q18z1]
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q11z0,q12z8,q13z1,q15z1]
             .linarith only[q12z9,q1z0]
             .linarith only[q4z1,q12z10]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q13z0,q4z1,q10z4,q7z1,eqL,q9z4,q2z3x2,q5z1,q6z0]
              .linarith only[hf,bi,cn,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q9z4,q10z4,q11z0,q12z11,q13z1]
            .linarith only[q1z0,q11z1]
            .linarith only[q11z2,q9z4,q7z1,q6z0]
           .linarith only[hf,bi,an,cn,eqL,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q9z4,q10z5]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ax2 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10|q12z11
             .linarith only[q12z0,q7z1]
             .linarith only[q6z0,q4z1,q7z1,q5z1,q2z3x2,q9z4,q10z6,q12z1,eqL]
             .linarith only[hf,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q9z4,q10z6,q11z0,q12z2]
             .linarith only[q10z6,q7z1,q12z3,q6z0,q2z3x2,q9z4,q4z1]
             .rcases ugX e (0) with q13z0|q13z1
              .linarith only[q6z0,q13z0,q9z4,ii]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q14z0,q12z4,q2z3x2,q4z1,q5z1,q13z1,eqL,q7z1]
               .rcases ugX Lq (3) with q15z0|q15z1
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q12z4,q13z1,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q11z0,q13z1,q14z1,q15z0,q16z1,q17z0]
                  .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q11z0,q13z1,q17z1]
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q11z0,q12z4,q13z1,q15z1]
             .linarith only[q12z5,q10z6]
             .rcases ugX e (0) with q13z0|q13z1
              .linarith only[q13z0,q6z0,ii,q9z4]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q12z6,q13z1,q2z3x2,q4z1,q14z0,q7z1,q5z1,eqL]
               .rcases ugX Lq (3) with q15z0|q15z1
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[a1,q13z1,q2z3x0,q7z1,q16z0,q12z6,q4z1,q2z3x2]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q11z0,q13z1,q14z1,q15z0,q16z1,q17z0]
                  .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q11z0,q13z1,q17z1]
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q11z0,q12z6,q13z1,q15z1]
             .linarith only[q9z4,q12z7,q7z1,q2z3x0,q10z6,q4z1,q6z0,q2z3x2]
             .rcases ugX e (0) with q13z0|q13z1
              .linarith only[q13z0,q9z4,q6z0,ii]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q2z3x0,q14z0,q5z1,q4z1,q12z8,q7z1,q2z3x2,q13z1,eqL]
               .rcases ugX Lq (3) with q15z0|q15z1
                .rcases ugX r (12) with q16z0|q16z1
                 .linarith only[q1z0,q16z0,q12z8,q2z3x2,q13z1,q7z1,q2z3x0]
                 .rcases ugX A (1) with q17z0|q17z1
                  .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q13z1,q16z1,q17z0]
                  .rcases ugX R (6) with q18z0|q18z1
                   .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q11z0,q13z1,q14z1,q15z0,q17z1,q18z0]
                   .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q11z0,q13z1,q18z1]
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q11z0,q12z8,q13z1,q15z1]
             .linarith only[q1z0,q12z9]
             .linarith only[q12z10,q4z1]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q9z4,q5z1,q7z1,q4z1,q2z3x2,q10z6,eqL,q13z0,q6z0]
              .rcases ugX r (11) with q14z0|q14z1
               .linarith only[q14z0,q7z1,q4z1,q6z0,q9z4,q2z3x2,q10z6]
               .linarith only[hf,bi,cn,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q9z4,q11z0,q12z11,q13z1,q14z1]
            .linarith only[q1z0,q11z1]
            .linarith only[q7z1,q6z0,q11z2,q9z4]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[q6z0,q5z1,q2z3x0,q10z7,q9z4,q12z0,q4z1,eqL,q2z3x2,q7z1]
             .rcases ugX B (1) with q13z0|q13z1
              .rcases ugX e (0) with q14z0|q14z1
               .linarith only[q6z0,q9z4,ii,q14z0]
               .rcases ugX R (5) with q15z0|q15z1
                .linarith only[q2z3x0,q1z0,q12z1,q13z0,eqL,q15z0,er0,q10z7,eu,b1]
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z1,q11z0,q14z1,q15z1,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z1,q11z0,q12z1,q13z0,q14z1,q16z1,q17z0]
                  .linarith only[hf,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z1,q11z0,q14z1,q17z1]
              .linarith only[hf,bi,cn,eqL,a1,b0,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q9z4,q10z7,q11z0,q13z1]
            .linarith only[q1z0,q11z1]
            .linarith only[q11z2,q7z1,q6z0,q9z4]
           .linarith only[q10z8,q1z0]
           .linarith only[q4z1,q10z9]
           .rcases ugX k (13) with q11z0|q11z1
            .linarith only[eqL,vn,q4z1,q2z3x2,q9z4,q2z3x1,q5z1,q11z0,q7z1]
            .rcases posY with q12z0|q12z1|q12z2
             .linarith only[hf,bi,cn,b1,s0,dlow,dt,q0z0,q2z3x2,q4z1,q6z0,q7z1,q8z3,q9z4,q10z10,q11z1,q12z0]
             .linarith only[q12z1,q1z0]
             .linarith only[q6z0,q7z1,q12z2,q9z4]
          .rcases ugX R (5) with q10z0|q10z1
           .linarith only[hf,bi,er0,cn,eqL,b1,s0,dlow,dt,q0z0,q2z3x0,q2z3x1,q2z3x2,q4z1,q5z1,q6z0,q7z1,q8z3,q9z5,q10z0]
           .rcases ugX k (13) with q11z0|q11z1
            .linarith only[eqL,q7z1,q11z0,q10z1,q4z1,q2z3x2,en,q5z1,er0]
            .linarith only[hf,bi,en,cn,a1,b1,s0,dlow,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z1,q8z3,q9z5,q11z1]
        .rcases sh with q8z0|q8z1|q8z2|q8z3
         .rcases ax1 with q9z0|q9z1|q9z2|q9z3|q9z4|q9z5|q9z6|q9z7|q9z8|q9z9|q9z10
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q1z0,q10z0]
           .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q9z0,q10z1]
           .linarith only[q10z2,q8z0]
           .rcases ugX r (10) with q11z0|q11z1
            .linarith only[an,q2z3x1,q11z0,vn,q1z0,q2z3x0,iv]
            .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q9z0,q10z3,q11z1]
           .linarith only[eu,q6z0,q10z4,q9z0]
           .linarith only[hf,bi,iv,cn,eqL,b1,dlow,dt,q0z0,q2z3x0,q2z3x1,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q10z5]
          .rcases ugX r (10) with q10z0|q10z1
           .linarith only[q2z3x0,an,vn,q1z0,q10z0,iv,q2z3x1]
           .rcases ugX i (0) with q11z0|q11z1
            .linarith only[q4z1,q7z2,q11z0,q2z3x2,q5z1,q10z1,eqL,q9z1]
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q12z0,q1z0]
             .linarith only[q5z1,eqL,q12z1,iv,q9z1,vn]
             .linarith only[q12z2,q8z0]
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z1,q11z1,q12z3]
             .linarith only[q6z0,eu,q12z4,q11z1]
             .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q10z1,q12z5]
          .linarith only[hf,ii,bi,an,cn,b1,dlow,hp,dt,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z0,q9z2]
          .linarith only[vn,q9z3,an,q2z3x1,q2z3x0,iv,q1z0]
          .rcases ax2 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5|q10z6|q10z7|q10z8|q10z9|q10z10|q10z11
           .rcases ax3 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5
            .linarith only[q1z0,q11z0]
            .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z0,q11z1]
            .linarith only[q11z2,q8z0]
            .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q9z4,q10z0,q11z3]
            .linarith only[q11z4,q6z0,eu,q10z0]
            .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q9z4,q11z5]
           .rcases ax3 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5
            .linarith only[q11z0,q1z0]
            .linarith only[q5z1,vn,iv,q10z1,eqL,q11z1]
            .linarith only[q8z0,q11z2]
            .linarith only[eu,q4z1,q11z3,q5z1,q2z3x0,eqL,q10z1,q9z4]
            .linarith only[q2z3x2,eu,q9z4,q4z1,q6z0,q11z4,eqL,q5z1,q10z1]
            .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q9z4,q11z5]
           .linarith only[hf,ii,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z0,q9z4,q10z2]
           .linarith only[q9z4,q10z3]
           .rcases ugX A (1) with q11z0|q11z1
            .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z4,q11z0]
            .rcases ugX w (23) with q12z0|q12z1
             .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z4,q11z1,q12z0]
             .rcases ax3 with q13z0|q13z1|q13z2|q13z3|q13z4|q13z5
              .linarith only[q13z0,q1z0]
              .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q12z1,q13z1]
              .linarith only[q8z0,q13z2]
              .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q12z1,q13z3]
              .rcases ugX R (6) with q14z0|q14z1
               .linarith only[q6z0,q2z3x2,q13z4,eu,q12z1,er0,q4z1,q14z0]
               .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q14z1]
              .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q10z4,q13z5]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q9z4,q10z5]
           .rcases ax3 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5
            .linarith only[q11z0,q1z0]
            .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z6,q11z1]
            .linarith only[q11z2,q8z0]
            .rcases ugX A (1) with q12z0|q12z1
             .linarith only[a1,q2z3x0,q10z6,eu,q11z3,q4z1,q12z0]
             .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z6,q11z3,q12z1]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[q2z3x2,q4z1,q5z1,eqL,q6z0,q10z6,q12z0,eu,q11z4]
             .rcases ugX B (1) with q13z0|q13z1
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[q6z0,eu,q10z6,q11z4,a1,q14z0,q2z3x2,q2z3x0,q4z1]
               .rcases ugX R (6) with q15z0|q15z1
                .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z2,q8z0,q12z1,q13z0,q14z1,q15z0]
                .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q15z1]
              .linarith only[hf,bi,cn,eqL,a1,b0,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z0,q10z6,q11z4,q13z1]
            .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q9z4,q11z5]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q9z4,q10z7]
           .rcases ax3 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5
            .linarith only[q1z0,q11z0]
            .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z8,q11z1]
            .linarith only[q8z0,q11z2]
            .rcases ugX w (22) with q12z0|q12z1
             .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z8,q12z0]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[q11z3,q13z0,q2z3x0,q4z1,a1,q12z1,eu]
              .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q11z3,q12z1,q13z1]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[q5z1,q6z0,eu,eqL,q2z3x0,q2z3x2,q10z8,q4z1,q11z4,q12z0]
             .rcases ugX Lq (3) with q13z0|q13z1
              .rcases ugX r (12) with q14z0|q14z1
               .linarith only[q14z0,eu,q6z0,q1z0,q2z3x2,q10z8,q2z3x0,q11z4]
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q14z1,q15z0]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z2,q8z0,q12z1,q13z0,q15z1,q16z0]
                 .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q16z1]
              .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z0,q10z8,q11z4,q13z1]
            .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q9z4,q11z5]
           .linarith only[q1z0,q10z9]
           .linarith only[q4z1,q10z10]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q9z4,q10z11]
          .linarith only[hf,ii,bi,an,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q9z5]
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q1z0,q10z0]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q9z6,q10z1]
           .linarith only[q8z0,q10z2]
           .rcases ugX i (0) with q11z0|q11z1
            .rcases ax2 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10|q12z11
             .linarith only[q12z0,q11z0]
             .linarith only[q9z6,q5z1,q12z1,q11z0,eqL,q7z2,q2z3x2,q4z1]
             .linarith only[hf,ii,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z0,q9z6,q12z2]
             .linarith only[q2z3x2,q12z3,q7z2,q4z1,q9z6,q11z0]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q12z4,q13z0]
              .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z3,q12z4,q13z1]
             .linarith only[q12z5,q9z6]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[a1,q4z1,q11z0,q2z3x0,q13z0,q12z6,q7z2,q2z3x2]
              .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z3,q12z6,q13z1]
             .linarith only[q12z7,q7z2,q2z3x0,q4z1,q2z3x2,q11z0,q9z6]
             .rcases ugX w (22) with q13z0|q13z1
              .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q12z8,q13z0]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[q13z1,q2z3x2,q14z0,q11z0,q4z1,q2z3x0,q7z2,a1]
               .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z3,q13z1,q14z1]
             .linarith only[q1z0,q12z9]
             .linarith only[q12z10,q4z1]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q2z3x2,q5z1,q11z0,q4z1,q7z2,eqL,q13z0,q9z6]
              .linarith only[hf,ii,bi,cn,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z0,q9z6,q12z11,q13z1]
            .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q9z6,q10z3,q11z1]
           .rcases ugX i (0) with q11z0|q11z1
            .rcases ax2 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10|q12z11
             .linarith only[q12z0,q11z0]
             .linarith only[q5z1,q4z1,q2z3x2,q7z2,q9z6,eqL,q11z0,q12z1]
             .linarith only[hf,ii,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z0,q9z6,q12z2]
             .linarith only[q4z1,q11z0,q7z2,q9z6,q12z3,q2z3x2]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q7z2,q2z3x2,q4z1,eqL,q13z0,q12z4,q5z1,q11z0]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q12z4,q15z0]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z2,q8z0,q13z1,q14z0,q15z1,q16z0]
                 .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q16z1]
               .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z0,q12z4,q14z1]
             .linarith only[q12z5,q9z6]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q13z0,q5z1,q7z2,eqL,q11z0,q12z6,q2z3x2,q4z1]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[q15z0,q2z3x2,q11z0,q2z3x0,q12z6,a1,q7z2,q4z1]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z2,q8z0,q13z1,q14z0,q15z1,q16z0]
                 .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q16z1]
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z0,q11z0,q12z6,q14z1]
             .linarith only[q2z3x2,q11z0,q2z3x0,q9z6,q12z7,q7z2,q4z1]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q7z2,q11z0,q2z3x2,q12z8,q4z1,eqL,q13z0,q5z1,q2z3x0]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX r (12) with q15z0|q15z1
                .linarith only[q1z0,q7z2,q12z8,q2z3x2,q2z3x0,q15z0,q11z0]
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q15z1,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z2,q8z0,q13z1,q14z0,q16z1,q17z0]
                  .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q17z1]
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z0,q11z0,q12z8,q14z1]
             .linarith only[q1z0,q12z9]
             .linarith only[q12z10,q4z1]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q5z1,eqL,q2z3x2,q4z1,q9z6,q11z0,q7z2,q13z0]
              .linarith only[hf,ii,bi,cn,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z0,q9z6,q12z11,q13z1]
            .linarith only[q6z0,eu,q10z4,q11z1]
           .linarith only[hf,bi,iv,cn,eqL,b1,dlow,dt,q0z0,q2z3x0,q2z3x1,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q10z5]
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q10z0,q1z0]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z1]
           .linarith only[q10z2,q8z0]
           .rcases ugX i (0) with q11z0|q11z1
            .rcases ugX R (5) with q12z0|q12z1
             .linarith only[eu,q2z3x2,er0,q9z7,q12z0,q1z0,q11z0,q2z3x0]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q12z1,q13z0]
              .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q10z3,q12z1,q13z1]
            .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q9z7,q10z3,q11z1]
           .rcases ugX i (0) with q11z0|q11z1
            .rcases ugX R (5) with q12z0|q12z1
             .linarith only[er0,eu,q2z3x2,q2z3x0,q11z0,q1z0,q9z7,q12z0]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q11z0,er0,q5z1,eqL,q4z1,q7z2,q13z0,q2z3x2,q12z1]
              .rcases ugX B (1) with q14z0|q14z1
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q12z1,q15z0]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z2,q8z0,q13z1,q14z0,q15z1,q16z0]
                 .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q16z1]
               .linarith only[hf,ii,bi,er0,cn,eqL,a1,b0,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z0,q12z1,q14z1]
            .linarith only[q6z0,eu,q10z4,q11z1]
           .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q9z7,q10z5]
          .linarith only[q1z0,q9z8]
          .linarith only[q4z1,q9z9]
          .rcases ugX r (10) with q10z0|q10z1
           .linarith only[q10z0,an,iv,q1z0,vn,q2z3x0,q2z3x1]
           .rcases ugX a (0) with q11z0|q11z1
            .linarith only[hf,ii,bi,cn,eqL,b1,dlow,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z0,q9z10,q10z1,q11z0]
            .rcases ugX i (0) with q12z0|q12z1
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q9z10,q11z1,q12z0]
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z0,q9z10,q10z1,q12z1]
         .linarith only[hf,ii,bi,cn,eqL,b1,s0,dlow,hp,dt,af,so2,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z1]
         .linarith only[hf,ii,bi,so,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z2]
         .rcases ax1 with q9z0|q9z1|q9z2|q9z3|q9z4|q9z5|q9z6|q9z7|q9z8|q9z9|q9z10
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q1z0,q10z0]
           .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z3,q9z0,q10z1]
           .rcases ugX k (13) with q11z0|q11z1
            .linarith only[q11z0,eqL,q4z1,q2z3x2,q5z1,q7z2,s0,iv,q10z2,vn,q8z3]
            .linarith only[hf,bi,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z3,q9z0,q11z1]
           .rcases ugX r (10) with q11z0|q11z1
            .linarith only[q2z3x0,q1z0,an,iv,vn,q2z3x1,q11z0]
            .rcases ugX ds (0) with q12z0|q12z1
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q9z0,q10z3,q11z1,q12z0]
             .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z3,q9z0,q10z3,q12z1]
           .linarith only[eu,q9z0,q10z4,q6z0]
           .linarith only[hf,bi,iv,cn,eqL,a1,b1,s0,dlow,d0,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z3,q10z5]
          .rcases ugX r (10) with q10z0|q10z1
           .linarith only[an,q1z0,q2z3x1,q10z0,vn,iv,q2z3x0]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX i (0) with q12z0|q12z1
             .linarith only[q7z2,q2z3x2,eqL,q4z1,q10z1,q12z0,q9z1,q5z1]
             .rcases ax3 with q13z0|q13z1|q13z2|q13z3|q13z4|q13z5
              .linarith only[q1z0,q13z0]
              .linarith only[eqL,q13z1,iv,vn,q9z1,q5z1]
              .linarith only[q11z0,q13z2]
              .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z1,q11z0,q12z1,q13z3]
              .linarith only[q13z4,q12z1,q6z0,eu]
              .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q10z1,q11z0,q13z5]
            .linarith only[q11z1,q1z0]
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q12z0,q1z0]
             .linarith only[eqL,q9z1,q5z1,q12z1,q11z2,eu]
             .linarith only[q12z2,iv,s0,q7z2,eqL,q4z1,vn,q9z1,q2z3x2,q8z3,q5z1]
             .rcases ugX ds (0) with q13z0|q13z1
              .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z1,q11z2,q12z3,q13z0]
              .linarith only[s0,q9z1,vn,q4z1,iv,q2z3x2,q8z3,q13z1,eqL,q5z1,q7z2]
             .linarith only[q12z4,q11z2,eu,q6z0]
             .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z3,q10z1,q11z2,q12z5]
          .linarith only[hf,ii,bi,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z3,q9z2]
          .linarith only[q1z0,q2z3x0,vn,q2z3x1,q9z3,an,iv]
          .rcases posY with q10z0|q10z1|q10z2
           .rcases ax2 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5|q11z6|q11z7|q11z8|q11z9|q11z10|q11z11
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q12z0,q1z0]
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z0,q11z0,q12z1]
             .linarith only[q10z0,q12z2]
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q9z4,q10z0,q11z0,q12z3]
             .linarith only[q11z0,q6z0,eu,q12z4]
             .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q9z4,q10z0,q12z5]
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q12z0,q1z0]
             .linarith only[q11z1,vn,iv,q5z1,q12z1,eqL]
             .linarith only[q12z2,q10z0]
             .linarith only[q5z1,q9z4,q12z3,eqL,eu,q4z1,q2z3x0,q11z1]
             .linarith only[q12z4,q9z4,q11z1,q2z3x2,q5z1,eqL,q6z0,q4z1,eu]
             .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q9z4,q10z0,q12z5]
            .linarith only[hf,ii,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q9z4,q10z0,q11z2]
            .linarith only[q9z4,q11z3]
            .rcases ugX A (1) with q12z0|q12z1
             .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z0,q11z4,q12z0]
             .rcases ugX w (23) with q13z0|q13z1
              .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q4z1,q5z1,q6z0,q7z2,q10z0,q11z4,q12z1,q13z0]
              .rcases ax3 with q14z0|q14z1|q14z2|q14z3|q14z4|q14z5
               .linarith only[q1z0,q14z0]
               .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z0,q13z1,q14z1]
               .linarith only[q14z2,q10z0]
               .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z0,q13z1,q14z3]
               .rcases ugX R (6) with q15z0|q15z1
                .linarith only[eu,q2z3x2,er0,q4z1,q13z1,q6z0,q14z4,q15z0]
                .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q10z0,q15z1]
               .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q10z0,q11z4,q14z5]
            .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q9z4,q10z0,q11z5]
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q1z0,q12z0]
             .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z0,q11z6,q12z1]
             .linarith only[q12z2,q10z0]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[q4z1,eu,q12z3,q11z6,a1,q13z0,q2z3x0]
              .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z0,q11z6,q12z3,q13z1]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q2z3x2,eu,eqL,q13z0,q5z1,q4z1,q12z4,q6z0,q11z6]
              .rcases ugX B (1) with q14z0|q14z1
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[q2z3x0,q4z1,q15z0,q12z4,q11z6,eu,q6z0,q2z3x2,a1]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z2,q10z0,q13z1,q14z0,q15z1,q16z0]
                 .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q10z0,q16z1]
               .linarith only[hf,bi,cn,eqL,a1,b0,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q10z0,q11z6,q12z4,q14z1]
             .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q9z4,q10z0,q12z5]
            .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q9z4,q10z0,q11z7]
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q1z0,q12z0]
             .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z0,q11z8,q12z1]
             .linarith only[q12z2,q10z0]
             .rcases ugX w (22) with q13z0|q13z1
              .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z0,q11z8,q13z0]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[a1,eu,q2z3x0,q12z3,q13z1,q4z1,q14z0]
               .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z0,q12z3,q13z1,q14z1]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q11z8,q12z4,q2z3x0,eu,q6z0,eqL,q13z0,q2z3x2,q5z1,q4z1]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX r (12) with q15z0|q15z1
                .linarith only[eu,q12z4,q1z0,q6z0,q15z0,q2z3x2,q11z8,q2z3x0]
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z0,q15z1,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z2,q10z0,q13z1,q14z0,q16z1,q17z0]
                  .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q10z0,q17z1]
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q10z0,q11z8,q12z4,q14z1]
             .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q9z4,q10z0,q12z5]
            .linarith only[q11z9,q1z0]
            .linarith only[q11z10,q4z1]
            .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q9z4,q10z0,q11z11]
           .linarith only[q1z0,q10z1]
           .rcases ax3 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5
            .linarith only[q11z0,q1z0]
            .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z3,q10z2,q11z1]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[iv,q4z1,q5z1,q12z0,q11z2,s0,q8z3,eqL,q2z3x2,q7z2,vn]
             .linarith only[hf,bi,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z3,q10z2,q12z1]
            .linarith only[hf,bi,cn,eqL,b1,s0,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z3,q9z4,q10z2,q11z3]
            .linarith only[eu,q10z2,q11z4,q6z0]
            .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z3,q9z4,q10z2,q11z5]
          .linarith only[hf,ii,bi,an,cn,eqL,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q9z5]
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q1z0,q10z0]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z3,q10z1]
           .rcases posY with q11z0|q11z1|q11z2
            .linarith only[q11z0,q10z2]
            .linarith only[q11z1,q1z0]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[q2z3x2,q5z1,q10z2,q12z0,iv,s0,q8z3,q4z1,eqL,q7z2,vn]
             .linarith only[hf,bi,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z3,q11z2,q12z1]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX i (0) with q12z0|q12z1
             .rcases ax2 with q13z0|q13z1|q13z2|q13z3|q13z4|q13z5|q13z6|q13z7|q13z8|q13z9|q13z10|q13z11
              .linarith only[q13z0,q12z0]
              .linarith only[q5z1,q7z2,q4z1,q12z0,q13z1,eqL,q2z3x2,q9z6]
              .linarith only[hf,ii,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q9z6,q11z0,q13z2]
              .linarith only[q9z6,q13z3,q2z3x2,q12z0,q7z2,q4z1]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q11z0,q13z4,q14z0]
               .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z3,q11z0,q13z4,q14z1]
              .linarith only[q9z6,q13z5]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[q4z1,a1,q14z0,q13z6,q2z3x2,q7z2,q12z0,q2z3x0]
               .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z3,q11z0,q13z6,q14z1]
              .linarith only[q12z0,q9z6,q4z1,q2z3x0,q7z2,q2z3x2,q13z7]
              .rcases ugX w (22) with q14z0|q14z1
               .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q11z0,q13z8,q14z0]
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[q12z0,q15z0,a1,q7z2,q2z3x0,q14z1,q4z1,q2z3x2]
                .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z3,q11z0,q14z1,q15z1]
              .linarith only[q1z0,q13z9]
              .linarith only[q13z10,q4z1]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q7z2,q12z0,q5z1,eqL,q14z0,q2z3x2,q4z1,q9z6]
               .linarith only[hf,ii,bi,cn,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q9z6,q11z0,q13z11,q14z1]
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q9z6,q10z3,q11z0,q12z1]
            .linarith only[q1z0,q11z1]
            .rcases ugX ds (0) with q12z0|q12z1
             .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q9z6,q10z3,q11z2,q12z0]
             .linarith only[hf,bi,cn,eqL,b1,s0,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z3,q10z3,q11z2,q12z1]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX i (0) with q12z0|q12z1
             .rcases ax2 with q13z0|q13z1|q13z2|q13z3|q13z4|q13z5|q13z6|q13z7|q13z8|q13z9|q13z10|q13z11
              .linarith only[q12z0,q13z0]
              .linarith only[q4z1,eqL,q13z1,q12z0,q9z6,q5z1,q7z2,q2z3x2]
              .linarith only[hf,ii,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q9z6,q11z0,q13z2]
              .linarith only[q12z0,q4z1,q7z2,q2z3x2,q13z3,q9z6]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[eqL,q7z2,q12z0,q4z1,q14z0,q13z4,q2z3x2,q5z1]
               .rcases ugX Lq (3) with q15z0|q15z1
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q11z0,q13z4,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z2,q11z0,q14z1,q15z0,q16z1,q17z0]
                  .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q11z0,q17z1]
                .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q11z0,q13z4,q15z1]
              .linarith only[q9z6,q13z5]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q13z6,eqL,q4z1,q7z2,q5z1,q2z3x2,q12z0,q14z0]
               .rcases ugX Lq (3) with q15z0|q15z1
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[q4z1,a1,q13z6,q2z3x0,q7z2,q12z0,q2z3x2,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z2,q11z0,q14z1,q15z0,q16z1,q17z0]
                  .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q11z0,q17z1]
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q11z0,q12z0,q13z6,q15z1]
              .linarith only[q13z7,q9z6,q7z2,q2z3x0,q4z1,q12z0,q2z3x2]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q5z1,q2z3x0,q2z3x2,q14z0,eqL,q12z0,q7z2,q4z1,q13z8]
               .rcases ugX Lq (3) with q15z0|q15z1
                .rcases ugX r (12) with q16z0|q16z1
                 .linarith only[q13z8,q2z3x0,q16z0,q12z0,q7z2,q1z0,q2z3x2]
                 .rcases ugX A (1) with q17z0|q17z1
                  .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q11z0,q16z1,q17z0]
                  .rcases ugX R (6) with q18z0|q18z1
                   .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z2,q11z0,q14z1,q15z0,q17z1,q18z0]
                   .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q11z0,q18z1]
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q11z0,q12z0,q13z8,q15z1]
              .linarith only[q13z9,q1z0]
              .linarith only[q13z10,q4z1]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q7z2,q12z0,q2z3x2,q14z0,q9z6,eqL,q5z1,q4z1]
               .linarith only[hf,ii,bi,cn,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q9z6,q11z0,q13z11,q14z1]
             .linarith only[q10z4,q6z0,q12z1,eu]
            .linarith only[q1z0,q11z1]
            .linarith only[q6z0,eu,q10z4,q11z2]
           .linarith only[hf,bi,iv,cn,eqL,a1,b1,s0,dlow,q0z0,q2z3x0,q2z3x1,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z3,q10z5]
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q10z0,q1z0]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z3,q10z1]
           .rcases posY with q11z0|q11z1|q11z2
            .linarith only[q11z0,q10z2]
            .linarith only[q11z1,q1z0]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[vn,s0,q5z1,q12z0,eqL,q8z3,q2z3x2,iv,q10z2,q7z2,q4z1]
             .linarith only[hf,bi,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q8z3,q11z2,q12z1]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX i (0) with q12z0|q12z1
             .rcases ugX R (5) with q13z0|q13z1
              .linarith only[er0,q2z3x0,q12z0,q1z0,q2z3x2,q13z0,eu,q9z7]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q11z0,q13z1,q14z0]
               .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q10z3,q11z0,q13z1,q14z1]
             .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q9z7,q10z3,q11z0,q12z1]
            .linarith only[q1z0,q11z1]
            .rcases ugX ds (0) with q12z0|q12z1
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q9z7,q10z3,q11z2,q12z0]
             .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z3,q10z3,q11z2,q12z1]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX i (0) with q12z0|q12z1
             .rcases ugX R (5) with q13z0|q13z1
              .linarith only[q9z7,q2z3x2,q13z0,q12z0,er0,eu,q2z3x0,q1z0]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q5z1,q14z0,eqL,q12z0,q13z1,q4z1,er0,q7z2,q2z3x2]
               .rcases ugX B (1) with q15z0|q15z1
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q11z0,q13z1,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z0,q7z2,q11z0,q14z1,q15z0,q16z1,q17z0]
                  .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q11z0,q17z1]
                .linarith only[hf,ii,bi,er0,cn,eqL,a1,b0,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z0,q7z2,q11z0,q13z1,q15z1]
             .linarith only[q12z1,eu,q6z0,q10z4]
            .linarith only[q11z1,q1z0]
            .linarith only[eu,q6z0,q11z2,q10z4]
           .linarith only[hf,bi,iv,cn,eqL,b1,s0,dlow,dt,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z3,q9z7,q10z5]
          .linarith only[q1z0,q9z8]
          .linarith only[q4z1,q9z9]
          .rcases ugX r (10) with q10z0|q10z1
           .linarith only[vn,iv,q1z0,an,q2z3x1,q10z0,q2z3x0]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX a (0) with q12z0|q12z1
             .linarith only[hf,ii,bi,cn,eqL,b1,dlow,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q9z10,q10z1,q11z0,q12z0]
             .rcases ugX i (0) with q13z0|q13z1
              .linarith only[hf,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q9z10,q11z0,q12z1,q13z0]
              .linarith only[hf,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q9z10,q10z1,q11z0,q13z1]
            .linarith only[q11z1,q1z0]
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q12z0,q1z0]
             .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,so2,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z3,q9z10,q11z2,q12z1]
             .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,so2,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z3,q9z10,q11z2,q12z2]
             .linarith only[hf,bi,cn,eqL,b1,s0,dlow,dt,q0z0,q2z3x0,q4z1,q5z1,q6z0,q7z2,q8z3,q9z10,q10z1,q11z2,q12z3]
             .linarith only[q6z0,eu,q11z2,q12z4]
             .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z0,q7z2,q8z3,q10z1,q11z2,q12z5]
       .linarith only[q1z0,q6z1]
       .rcases av1 with q7z0|q7z1
        .rcases sh with q8z0|q8z1|q8z2|q8z3
         .rcases ax1 with q9z0|q9z1|q9z2|q9z3|q9z4|q9z5|q9z6|q9z7|q9z8|q9z9|q9z10
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q10z0,q1z0]
           .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q9z0,q10z1]
           .linarith only[q8z0,q10z2]
           .rcases ugX r (10) with q11z0|q11z1
            .linarith only[vn,q2z3x0,q2z3x1,q1z0,q11z0,an,iv]
            .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q9z0,q10z3,q11z1]
           .linarith only[eu,q10z4,q7z0,q9z0]
           .linarith only[hf,bi,iv,cn,eqL,b1,dlow,dt,q0z0,q2z3x0,q2z3x1,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q10z5]
          .rcases ugX r (10) with q10z0|q10z1
           .linarith only[q2z3x1,iv,q10z0,q2z3x0,vn,q1z0,an]
           .rcases ugX i (0) with q11z0|q11z1
            .linarith only[q6z2,q11z0,q5z1,q4z1,q10z1,eqL,q2z3x2,q9z1]
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q12z0,q1z0]
             .linarith only[vn,q5z1,iv,q12z1,eqL,q9z1]
             .linarith only[q8z0,q12z2]
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z1,q11z1,q12z3]
             .linarith only[q12z4,q11z1,eu,q7z0]
             .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q10z1,q12z5]
          .linarith only[hf,ii,bi,an,cn,b1,dlow,hp,dt,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z0,q9z2]
          .linarith only[iv,q9z3,an,q2z3x1,vn,q1z0,q2z3x0]
          .rcases ax2 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5|q10z6|q10z7|q10z8|q10z9|q10z10|q10z11
           .rcases ax3 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5
            .linarith only[q11z0,q1z0]
            .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z0,q11z1]
            .linarith only[q8z0,q11z2]
            .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q9z4,q10z0,q11z3]
            .linarith only[eu,q7z0,q11z4,q10z0]
            .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q9z4,q11z5]
           .rcases ax3 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5
            .linarith only[q11z0,q1z0]
            .linarith only[eqL,q5z1,iv,q10z1,vn,q11z1]
            .linarith only[q8z0,q11z2]
            .linarith only[q5z1,q2z3x0,q11z3,eqL,q9z4,eu,q4z1,q10z1]
            .linarith only[q7z0,q2z3x2,q9z4,q5z1,eqL,eu,q4z1,q10z1,q11z4]
            .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q9z4,q11z5]
           .linarith only[hf,ii,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z0,q9z4,q10z2]
           .linarith only[q9z4,q10z3]
           .rcases ugX A (1) with q11z0|q11z1
            .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z4,q11z0]
            .rcases ugX w (23) with q12z0|q12z1
             .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z4,q11z1,q12z0]
             .rcases ax3 with q13z0|q13z1|q13z2|q13z3|q13z4|q13z5
              .linarith only[q1z0,q13z0]
              .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q12z1,q13z1]
              .linarith only[q13z2,q8z0]
              .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q12z1,q13z3]
              .rcases ugX R (6) with q14z0|q14z1
               .linarith only[q12z1,er0,eu,q2z3x2,q13z4,q7z0,q4z1,q14z0]
               .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q14z1]
              .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q10z4,q13z5]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q9z4,q10z5]
           .rcases ax3 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5
            .linarith only[q1z0,q11z0]
            .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z6,q11z1]
            .linarith only[q8z0,q11z2]
            .rcases ugX A (1) with q12z0|q12z1
             .linarith only[a1,q2z3x0,q12z0,q4z1,eu,q11z3,q10z6]
             .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z6,q11z3,q12z1]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[eu,q2z3x2,q11z4,q5z1,eqL,q4z1,q10z6,q12z0,q7z0]
             .rcases ugX B (1) with q13z0|q13z1
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[q4z1,q10z6,a1,q11z4,q2z3x0,eu,q2z3x2,q7z0,q14z0]
               .rcases ugX R (6) with q15z0|q15z1
                .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z2,q7z0,q8z0,q12z1,q13z0,q14z1,q15z0]
                .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q15z1]
              .linarith only[hf,bi,cn,eqL,a1,b0,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z0,q10z6,q11z4,q13z1]
            .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q9z4,q11z5]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q9z4,q10z7]
           .rcases ax3 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5
            .linarith only[q11z0,q1z0]
            .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z8,q11z1]
            .linarith only[q8z0,q11z2]
            .rcases ugX w (22) with q12z0|q12z1
             .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z8,q12z0]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[q2z3x0,a1,q12z1,q4z1,eu,q11z3,q13z0]
              .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q11z3,q12z1,q13z1]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[eu,eqL,q4z1,q11z4,q2z3x2,q7z0,q2z3x0,q12z0,q5z1,q10z8]
             .rcases ugX Lq (3) with q13z0|q13z1
              .rcases ugX r (12) with q14z0|q14z1
               .linarith only[q1z0,q11z4,q10z8,q14z0,q2z3x2,q2z3x0,q7z0,eu]
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q14z1,q15z0]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z2,q7z0,q8z0,q12z1,q13z0,q15z1,q16z0]
                 .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q16z1]
              .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z0,q10z8,q11z4,q13z1]
            .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q9z4,q11z5]
           .linarith only[q1z0,q10z9]
           .linarith only[q10z10,q4z1]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q9z4,q10z11]
          .linarith only[hf,ii,bi,an,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q9z5]
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q10z0,q1z0]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q9z6,q10z1]
           .linarith only[q8z0,q10z2]
           .rcases ugX i (0) with q11z0|q11z1
            .rcases ax2 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10|q12z11
             .linarith only[q12z0,q11z0]
             .linarith only[q5z1,q11z0,q12z1,eqL,q4z1,q6z2,q9z6,q2z3x2]
             .linarith only[hf,ii,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z0,q9z6,q12z2]
             .linarith only[q4z1,q2z3x2,q6z2,q11z0,q12z3,q9z6]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q12z4,q13z0]
              .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z3,q12z4,q13z1]
             .linarith only[q9z6,q12z5]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[q13z0,q11z0,q4z1,q2z3x2,q6z2,q2z3x0,q12z6,a1]
              .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z3,q12z6,q13z1]
             .linarith only[q11z0,q12z7,q6z2,q2z3x0,q2z3x2,q4z1,q9z6]
             .rcases ugX w (22) with q13z0|q13z1
              .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q12z8,q13z0]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[q6z2,q14z0,q13z1,q2z3x2,q4z1,a1,q2z3x0,q11z0]
               .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z3,q13z1,q14z1]
             .linarith only[q12z9,q1z0]
             .linarith only[q12z10,q4z1]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q2z3x2,q11z0,q9z6,q13z0,q6z2,q4z1,eqL,q5z1]
              .linarith only[hf,ii,bi,cn,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z0,q9z6,q12z11,q13z1]
            .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q9z6,q10z3,q11z1]
           .rcases ugX i (0) with q11z0|q11z1
            .rcases ax2 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10|q12z11
             .linarith only[q11z0,q12z0]
             .linarith only[q9z6,q2z3x2,q6z2,q5z1,eqL,q11z0,q12z1,q4z1]
             .linarith only[hf,ii,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z0,q9z6,q12z2]
             .linarith only[q9z6,q4z1,q11z0,q2z3x2,q6z2,q12z3]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q12z4,q6z2,q2z3x2,q11z0,q5z1,q13z0,eqL,q4z1]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q12z4,q15z0]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z2,q7z0,q8z0,q13z1,q14z0,q15z1,q16z0]
                 .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q16z1]
               .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z0,q12z4,q14z1]
             .linarith only[q9z6,q12z5]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q13z0,q5z1,q6z2,eqL,q12z6,q11z0,q2z3x2,q4z1]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[q2z3x0,a1,q12z6,q6z2,q11z0,q4z1,q15z0,q2z3x2]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z2,q7z0,q8z0,q13z1,q14z0,q15z1,q16z0]
                 .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q16z1]
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z0,q11z0,q12z6,q14z1]
             .linarith only[q2z3x0,q11z0,q9z6,q2z3x2,q12z7,q4z1,q6z2]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q2z3x2,q6z2,q4z1,q5z1,eqL,q13z0,q11z0,q2z3x0,q12z8]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX r (12) with q15z0|q15z1
                .linarith only[q15z0,q6z2,q12z8,q2z3x0,q2z3x2,q11z0,q1z0]
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q15z1,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z2,q7z0,q8z0,q13z1,q14z0,q16z1,q17z0]
                  .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q17z1]
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z0,q11z0,q12z8,q14z1]
             .linarith only[q1z0,q12z9]
             .linarith only[q4z1,q12z10]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q4z1,eqL,q9z6,q13z0,q2z3x2,q5z1,q6z2,q11z0]
              .linarith only[hf,ii,bi,cn,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z0,q9z6,q12z11,q13z1]
            .linarith only[eu,q11z1,q7z0,q10z4]
           .linarith only[hf,bi,iv,cn,eqL,b1,dlow,dt,q0z0,q2z3x0,q2z3x1,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q10z5]
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q1z0,q10z0]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z1]
           .linarith only[q8z0,q10z2]
           .rcases ugX i (0) with q11z0|q11z1
            .rcases ugX R (5) with q12z0|q12z1
             .linarith only[q12z0,q2z3x2,eu,q11z0,q1z0,er0,q9z7,q2z3x0]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q12z1,q13z0]
              .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q10z3,q12z1,q13z1]
            .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q9z7,q10z3,q11z1]
           .rcases ugX i (0) with q11z0|q11z1
            .rcases ugX R (5) with q12z0|q12z1
             .linarith only[q2z3x0,eu,er0,q9z7,q2z3x2,q1z0,q11z0,q12z0]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q11z0,q5z1,er0,eqL,q6z2,q12z1,q4z1,q2z3x2,q13z0]
              .rcases ugX B (1) with q14z0|q14z1
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q12z1,q15z0]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z2,q7z0,q8z0,q13z1,q14z0,q15z1,q16z0]
                 .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q16z1]
               .linarith only[hf,ii,bi,er0,cn,eqL,a1,b0,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z0,q12z1,q14z1]
            .linarith only[q7z0,q10z4,eu,q11z1]
           .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q9z7,q10z5]
          .linarith only[q1z0,q9z8]
          .linarith only[q4z1,q9z9]
          .rcases ugX r (10) with q10z0|q10z1
           .linarith only[iv,vn,an,q1z0,q10z0,q2z3x1,q2z3x0]
           .rcases ugX a (0) with q11z0|q11z1
            .linarith only[hf,ii,bi,cn,eqL,b1,dlow,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z0,q9z10,q10z1,q11z0]
            .rcases ugX i (0) with q12z0|q12z1
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q9z10,q11z1,q12z0]
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z0,q9z10,q10z1,q12z1]
         .linarith only[hf,ii,bi,cn,eqL,b1,s0,dlow,hp,dt,af,so2,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z1]
         .linarith only[hf,ii,bi,so,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z2]
         .rcases ax1 with q9z0|q9z1|q9z2|q9z3|q9z4|q9z5|q9z6|q9z7|q9z8|q9z9|q9z10
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q10z0,q1z0]
           .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z3,q9z0,q10z1]
           .rcases ugX k (13) with q11z0|q11z1
            .linarith only[q11z0,q4z1,q6z2,q5z1,vn,q8z3,s0,q10z2,eqL,iv,q2z3x2]
            .linarith only[hf,bi,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z3,q9z0,q11z1]
           .rcases ugX r (10) with q11z0|q11z1
            .linarith only[q2z3x0,q1z0,q2z3x1,vn,q11z0,an,iv]
            .rcases ugX ds (0) with q12z0|q12z1
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q9z0,q10z3,q11z1,q12z0]
             .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z3,q9z0,q10z3,q12z1]
           .linarith only[eu,q7z0,q10z4,q9z0]
           .linarith only[hf,bi,iv,cn,eqL,a1,b1,s0,dlow,d0,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z3,q10z5]
          .rcases ugX r (10) with q10z0|q10z1
           .linarith only[iv,vn,q2z3x1,q10z0,an,q2z3x0,q1z0]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX i (0) with q12z0|q12z1
             .linarith only[q12z0,q4z1,q2z3x2,eqL,q6z2,q9z1,q10z1,q5z1]
             .rcases ax3 with q13z0|q13z1|q13z2|q13z3|q13z4|q13z5
              .linarith only[q13z0,q1z0]
              .linarith only[q9z1,eqL,q5z1,iv,vn,q13z1]
              .linarith only[q11z0,q13z2]
              .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z1,q11z0,q12z1,q13z3]
              .linarith only[eu,q7z0,q12z1,q13z4]
              .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q10z1,q11z0,q13z5]
            .linarith only[q11z1,q1z0]
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q1z0,q12z0]
             .linarith only[q12z1,eqL,eu,q9z1,q5z1,q11z2]
             .linarith only[s0,eqL,iv,q9z1,q5z1,q4z1,q8z3,q2z3x2,q12z2,vn,q6z2]
             .rcases ugX ds (0) with q13z0|q13z1
              .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z1,q11z2,q12z3,q13z0]
              .linarith only[eqL,q4z1,iv,s0,q8z3,q2z3x2,q9z1,q5z1,q13z1,vn,q6z2]
             .linarith only[eu,q12z4,q7z0,q11z2]
             .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z3,q10z1,q11z2,q12z5]
          .linarith only[hf,ii,bi,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z3,q9z2]
          .linarith only[q1z0,q2z3x1,iv,vn,q9z3,an,q2z3x0]
          .rcases posY with q10z0|q10z1|q10z2
           .rcases ax2 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5|q11z6|q11z7|q11z8|q11z9|q11z10|q11z11
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q1z0,q12z0]
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z0,q11z0,q12z1]
             .linarith only[q10z0,q12z2]
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q9z4,q10z0,q11z0,q12z3]
             .linarith only[eu,q7z0,q11z0,q12z4]
             .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q9z4,q10z0,q12z5]
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q1z0,q12z0]
             .linarith only[q11z1,vn,q5z1,iv,q12z1,eqL]
             .linarith only[q10z0,q12z2]
             .linarith only[q9z4,q5z1,eqL,eu,q4z1,q12z3,q2z3x0,q11z1]
             .linarith only[q12z4,eqL,q7z0,q5z1,q2z3x2,q4z1,q11z1,eu,q9z4]
             .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q9z4,q10z0,q12z5]
            .linarith only[hf,ii,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q9z4,q10z0,q11z2]
            .linarith only[q11z3,q9z4]
            .rcases ugX A (1) with q12z0|q12z1
             .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z0,q11z4,q12z0]
             .rcases ugX w (23) with q13z0|q13z1
              .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q4z1,q5z1,q6z2,q7z0,q10z0,q11z4,q12z1,q13z0]
              .rcases ax3 with q14z0|q14z1|q14z2|q14z3|q14z4|q14z5
               .linarith only[q14z0,q1z0]
               .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z0,q13z1,q14z1]
               .linarith only[q10z0,q14z2]
               .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z0,q13z1,q14z3]
               .rcases ugX R (6) with q15z0|q15z1
                .linarith only[er0,eu,q13z1,q4z1,q2z3x2,q15z0,q14z4,q7z0]
                .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q10z0,q15z1]
               .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q10z0,q11z4,q14z5]
            .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q9z4,q10z0,q11z5]
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q1z0,q12z0]
             .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z0,q11z6,q12z1]
             .linarith only[q12z2,q10z0]
             .rcases ugX A (1) with q13z0|q13z1
              .linarith only[eu,q2z3x0,q4z1,q12z3,q13z0,q11z6,a1]
              .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z0,q11z6,q12z3,q13z1]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[eqL,q2z3x2,eu,q5z1,q4z1,q13z0,q12z4,q11z6,q7z0]
              .rcases ugX B (1) with q14z0|q14z1
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[q2z3x0,q12z4,q4z1,q2z3x2,q15z0,eu,a1,q7z0,q11z6]
                .rcases ugX R (6) with q16z0|q16z1
                 .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z2,q7z0,q10z0,q13z1,q14z0,q15z1,q16z0]
                 .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q10z0,q16z1]
               .linarith only[hf,bi,cn,eqL,a1,b0,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q10z0,q11z6,q12z4,q14z1]
             .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q9z4,q10z0,q12z5]
            .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q9z4,q10z0,q11z7]
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q12z0,q1z0]
             .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z0,q11z8,q12z1]
             .linarith only[q12z2,q10z0]
             .rcases ugX w (22) with q13z0|q13z1
              .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z0,q11z8,q13z0]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[a1,q12z3,q2z3x0,q13z1,q4z1,q14z0,eu]
               .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z0,q12z3,q13z1,q14z1]
             .rcases ugX k (13) with q13z0|q13z1
              .linarith only[q11z8,q4z1,eqL,q7z0,q13z0,eu,q12z4,q5z1,q2z3x2,q2z3x0]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX r (12) with q15z0|q15z1
                .linarith only[q12z4,q1z0,q11z8,q2z3x0,q15z0,eu,q7z0,q2z3x2]
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z0,q15z1,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z2,q7z0,q10z0,q13z1,q14z0,q16z1,q17z0]
                  .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q10z0,q17z1]
               .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q10z0,q11z8,q12z4,q14z1]
             .linarith only[hf,bi,iv,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q9z4,q10z0,q12z5]
            .linarith only[q1z0,q11z9]
            .linarith only[q11z10,q4z1]
            .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q9z4,q10z0,q11z11]
           .linarith only[q10z1,q1z0]
           .rcases ax3 with q11z0|q11z1|q11z2|q11z3|q11z4|q11z5
            .linarith only[q1z0,q11z0]
            .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z3,q10z2,q11z1]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[q6z2,q11z2,q12z0,s0,iv,q4z1,q5z1,vn,eqL,q2z3x2,q8z3]
             .linarith only[hf,bi,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z3,q10z2,q12z1]
            .linarith only[hf,bi,cn,eqL,b1,s0,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z3,q9z4,q10z2,q11z3]
            .linarith only[eu,q10z2,q11z4,q7z0]
            .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z3,q9z4,q10z2,q11z5]
          .linarith only[hf,ii,bi,an,cn,eqL,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q9z5]
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q1z0,q10z0]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z3,q10z1]
           .rcases posY with q11z0|q11z1|q11z2
            .linarith only[q11z0,q10z2]
            .linarith only[q1z0,q11z1]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[q5z1,q12z0,s0,q8z3,q4z1,q2z3x2,q6z2,iv,q10z2,eqL,vn]
             .linarith only[hf,bi,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z3,q11z2,q12z1]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX i (0) with q12z0|q12z1
             .rcases ax2 with q13z0|q13z1|q13z2|q13z3|q13z4|q13z5|q13z6|q13z7|q13z8|q13z9|q13z10|q13z11
              .linarith only[q12z0,q13z0]
              .linarith only[q9z6,q6z2,q2z3x2,q12z0,q4z1,eqL,q13z1,q5z1]
              .linarith only[hf,ii,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q9z6,q11z0,q13z2]
              .linarith only[q9z6,q13z3,q6z2,q4z1,q12z0,q2z3x2]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q11z0,q13z4,q14z0]
               .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z3,q11z0,q13z4,q14z1]
              .linarith only[q9z6,q13z5]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[q4z1,q6z2,q13z6,q2z3x2,q14z0,q12z0,a1,q2z3x0]
               .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z3,q11z0,q13z6,q14z1]
              .linarith only[q12z0,q9z6,q6z2,q13z7,q2z3x2,q2z3x0,q4z1]
              .rcases ugX w (22) with q14z0|q14z1
               .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q11z0,q13z8,q14z0]
               .rcases ugX A (1) with q15z0|q15z1
                .linarith only[q12z0,q6z2,q2z3x0,a1,q15z0,q4z1,q2z3x2,q14z1]
                .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z3,q11z0,q14z1,q15z1]
              .linarith only[q1z0,q13z9]
              .linarith only[q13z10,q4z1]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q14z0,q4z1,eqL,q5z1,q12z0,q2z3x2,q9z6,q6z2]
               .linarith only[hf,ii,bi,cn,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q9z6,q11z0,q13z11,q14z1]
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q9z6,q10z3,q11z0,q12z1]
            .linarith only[q11z1,q1z0]
            .rcases ugX ds (0) with q12z0|q12z1
             .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q9z6,q10z3,q11z2,q12z0]
             .linarith only[hf,bi,cn,eqL,b1,s0,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z3,q10z3,q11z2,q12z1]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX i (0) with q12z0|q12z1
             .rcases ax2 with q13z0|q13z1|q13z2|q13z3|q13z4|q13z5|q13z6|q13z7|q13z8|q13z9|q13z10|q13z11
              .linarith only[q13z0,q12z0]
              .linarith only[q4z1,q5z1,q13z1,eqL,q6z2,q12z0,q2z3x2,q9z6]
              .linarith only[hf,ii,bi,cn,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q9z6,q11z0,q13z2]
              .linarith only[q4z1,q6z2,q13z3,q2z3x2,q12z0,q9z6]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q14z0,q12z0,eqL,q2z3x2,q4z1,q6z2,q13z4,q5z1]
               .rcases ugX Lq (3) with q15z0|q15z1
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q11z0,q13z4,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z2,q7z0,q11z0,q14z1,q15z0,q16z1,q17z0]
                  .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q11z0,q17z1]
                .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q11z0,q13z4,q15z1]
              .linarith only[q9z6,q13z5]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q14z0,q13z6,q6z2,q5z1,q4z1,q2z3x2,eqL,q12z0]
               .rcases ugX Lq (3) with q15z0|q15z1
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[q2z3x0,q16z0,q4z1,q6z2,a1,q13z6,q12z0,q2z3x2]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z2,q7z0,q11z0,q14z1,q15z0,q16z1,q17z0]
                  .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q11z0,q17z1]
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q11z0,q12z0,q13z6,q15z1]
              .linarith only[q6z2,q9z6,q13z7,q2z3x2,q12z0,q4z1,q2z3x0]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q2z3x2,q5z1,eqL,q6z2,q14z0,q4z1,q12z0,q2z3x0,q13z8]
               .rcases ugX Lq (3) with q15z0|q15z1
                .rcases ugX r (12) with q16z0|q16z1
                 .linarith only[q6z2,q2z3x0,q12z0,q1z0,q13z8,q16z0,q2z3x2]
                 .rcases ugX A (1) with q17z0|q17z1
                  .linarith only[hf,ii,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q11z0,q16z1,q17z0]
                  .rcases ugX R (6) with q18z0|q18z1
                   .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z2,q7z0,q11z0,q14z1,q15z0,q17z1,q18z0]
                   .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q11z0,q18z1]
                .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q11z0,q12z0,q13z8,q15z1]
              .linarith only[q13z9,q1z0]
              .linarith only[q13z10,q4z1]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q2z3x2,q14z0,eqL,q5z1,q6z2,q9z6,q12z0,q4z1]
               .linarith only[hf,ii,bi,cn,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q9z6,q11z0,q13z11,q14z1]
             .linarith only[q10z4,eu,q12z1,q7z0]
            .linarith only[q1z0,q11z1]
            .linarith only[q11z2,q7z0,q10z4,eu]
           .linarith only[hf,bi,iv,cn,eqL,a1,b1,s0,dlow,q0z0,q2z3x0,q2z3x1,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z3,q10z5]
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q1z0,q10z0]
           .linarith only[hf,ii,bi,cn,eqL,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z3,q10z1]
           .rcases posY with q11z0|q11z1|q11z2
            .linarith only[q10z2,q11z0]
            .linarith only[q1z0,q11z1]
            .rcases ugX k (13) with q12z0|q12z1
             .linarith only[q8z3,s0,q4z1,q5z1,q2z3x2,vn,q6z2,q12z0,iv,eqL,q10z2]
             .linarith only[hf,bi,cn,a1,b1,s0,dlow,hp,so2,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q8z3,q11z2,q12z1]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX i (0) with q12z0|q12z1
             .rcases ugX R (5) with q13z0|q13z1
              .linarith only[q2z3x0,er0,q1z0,q9z7,q12z0,q2z3x2,eu,q13z0]
              .rcases ugX A (1) with q14z0|q14z1
               .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q11z0,q13z1,q14z0]
               .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q10z3,q11z0,q13z1,q14z1]
             .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q9z7,q10z3,q11z0,q12z1]
            .linarith only[q1z0,q11z1]
            .rcases ugX ds (0) with q12z0|q12z1
             .linarith only[hf,bi,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q9z7,q10z3,q11z2,q12z0]
             .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z3,q10z3,q11z2,q12z1]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX i (0) with q12z0|q12z1
             .rcases ugX R (5) with q13z0|q13z1
              .linarith only[q2z3x2,q12z0,eu,q13z0,er0,q9z7,q1z0,q2z3x0]
              .rcases ugX k (13) with q14z0|q14z1
               .linarith only[q5z1,q13z1,q14z0,eqL,q4z1,q12z0,er0,q6z2,q2z3x2]
               .rcases ugX B (1) with q15z0|q15z1
                .rcases ugX A (1) with q16z0|q16z1
                 .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q11z0,q13z1,q16z0]
                 .rcases ugX R (6) with q17z0|q17z1
                  .linarith only[hf,ii,bi,er0,cn,eqL,b1,dlow,hp,q0z0,q4z1,q6z2,q7z0,q11z0,q14z1,q15z0,q16z1,q17z0]
                  .linarith only[hf,ii,bi,er0,cn,eqL,a1,b1,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q11z0,q17z1]
                .linarith only[hf,ii,bi,er0,cn,eqL,a1,b0,dlow,hp,q0z0,q2z3x0,q2z3x2,q4z1,q6z2,q7z0,q11z0,q13z1,q15z1]
             .linarith only[q10z4,q12z1,eu,q7z0]
            .linarith only[q1z0,q11z1]
            .linarith only[eu,q7z0,q11z2,q10z4]
           .linarith only[hf,bi,iv,cn,eqL,b1,s0,dlow,dt,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z3,q9z7,q10z5]
          .linarith only[q1z0,q9z8]
          .linarith only[q4z1,q9z9]
          .rcases ugX r (10) with q10z0|q10z1
           .linarith only[q2z3x1,q1z0,an,iv,q10z0,q2z3x0,vn]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX a (0) with q12z0|q12z1
             .linarith only[hf,ii,bi,cn,eqL,b1,dlow,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q9z10,q10z1,q11z0,q12z0]
             .rcases ugX i (0) with q13z0|q13z1
              .linarith only[hf,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q9z10,q11z0,q12z1,q13z0]
              .linarith only[hf,bi,cn,eqL,a1,b1,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q9z10,q10z1,q11z0,q13z1]
            .linarith only[q11z1,q1z0]
            .rcases ax3 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5
             .linarith only[q12z0,q1z0]
             .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,so2,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z3,q9z10,q11z2,q12z1]
             .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,so2,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z3,q9z10,q11z2,q12z2]
             .linarith only[hf,bi,cn,eqL,b1,s0,dlow,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z0,q8z3,q9z10,q10z1,q11z2,q12z3]
             .linarith only[q7z0,q12z4,eu,q11z2]
             .linarith only[hf,bi,cn,eqL,a1,b1,s0,dlow,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z0,q8z3,q10z1,q11z2,q12z5]
        .rcases posV with q8z0|q8z1
         .rcases ugX v (0) with q9z0|q9z1
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q1z0,q10z0]
           .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z0,q9z0,q10z1]
           .linarith only[q8z0,q10z2]
           .rcases ugX i (0) with q11z0|q11z1
            .rcases ugX r (11) with q12z0|q12z1
             .linarith only[q11z0,q2z3x2,q2z3x0,q12z0,q1z0,q7z1,q6z2]
             .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z0,q9z0,q12z1]
            .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z0,q9z0,q10z3,q11z1]
           .rcases ugX i (0) with q11z0|q11z1
            .rcases ugX r (11) with q12z0|q12z1
             .linarith only[q6z2,q11z0,q2z3x0,q7z1,q2z3x2,q12z0,q1z0]
             .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z0,q9z0,q12z1]
            .linarith only[eu,q9z0,q11z1,q10z4]
           .linarith only[hf,bi,vn,iv,cn,eqL,b1,dlow,dt,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z1,q8z0,q10z5]
          .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q2z3x1,q4z1,q5z1,q6z2,q7z1,q8z0,q9z1]
         .rcases sh with q9z0|q9z1|q9z2|q9z3
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q10z0,q1z0]
           .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z1,q9z0,q10z1]
           .linarith only[q10z2,q9z0]
           .rcases ugX i (0) with q11z0|q11z1
            .rcases ugX r (11) with q12z0|q12z1
             .linarith only[q1z0,q6z2,q11z0,q12z0,q2z3x2,q2z3x0,q7z1]
             .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z1,q9z0,q12z1]
            .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z1,q9z0,q10z3,q11z1]
           .rcases ugX i (0) with q11z0|q11z1
            .rcases ugX r (11) with q12z0|q12z1
             .linarith only[q6z2,q12z0,q2z3x0,q1z0,q7z1,q11z0,q2z3x2]
             .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z1,q9z0,q12z1]
            .linarith only[eu,q11z1,q10z4,q8z1]
           .linarith only[hf,bi,iv,cn,eqL,b1,dlow,dt,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z1,q8z1,q9z0,q10z5]
          .linarith only[hf,ii,bi,cn,eqL,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z1,q9z1]
          .linarith only[hf,bi,iv,cn,eqL,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z1,q9z2]
          .rcases ax3 with q10z0|q10z1|q10z2|q10z3|q10z4|q10z5
           .linarith only[q1z0,q10z0]
           .linarith only[hf,ii,bi,cn,eqL,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z1,q10z1]
           .linarith only[a0,dt,q7z1,q10z2]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX i (0) with q12z0|q12z1
             .rcases ugX r (11) with q13z0|q13z1
              .linarith only[q12z0,q7z1,q2z3x2,q6z2,q13z0,q2z3x0,q1z0]
              .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z1,q11z0,q13z1]
             .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z1,q10z3,q11z0,q12z1]
            .linarith only[q1z0,q11z1]
            .rcases ugX ds (0) with q12z0|q12z1
             .linarith only[hf,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z1,q10z3,q11z2,q12z0]
             .linarith only[a0,q7z1,q12z1,dt]
           .rcases posY with q11z0|q11z1|q11z2
            .rcases ugX i (0) with q12z0|q12z1
             .rcases ugX r (11) with q13z0|q13z1
              .linarith only[q7z1,q2z3x2,q6z2,q13z0,q2z3x0,q12z0,q1z0]
              .linarith only[hf,ii,bi,cn,eqL,b1,dlow,hp,dt,q0z0,q2z3x0,q4z1,q5z1,q6z2,q7z1,q8z1,q11z0,q13z1]
             .linarith only[q8z1,q10z4,eu,q12z1]
            .linarith only[q1z0,q11z1]
            .linarith only[q11z2,eu,q10z4,q8z1]
           .linarith only[hf,bi,iv,cn,eqL,b1,s0,dlow,dt,q0z0,q2z3x0,q2z3x2,q4z1,q5z1,q6z2,q7z1,q8z1,q9z3,q10z5]
     .rcases ugX C (0) with q5z0|q5z1
      .linarith only[q5z0,c1,q4z2x0,eqC]
      .rcases ugX B (3) with q6z0|q6z1
       .rcases ugX G (2) with q7z0|q7z1
        .linarith only[hf,ii,bi,vn,en,so,eqG,eqC,b1,s0,dlow,hp,dt,af,so2,q0z0,q2z3x0,q2z3x1,q5z1,q7z0]
        .linarith only[hf,ii,bi,vn,en,so,an,eqL,eqG,eqC,b1,s0,dlow,hp,dt,af,q0z0,q2z3x0,q5z1,q6z0,q7z1]
       .rcases ugX C (1) with q7z0|q7z1
        .rcases ugX k (32) with q8z0|q8z1
         .linarith only[hf,ii,bi,vn,en,eqL,eqC,c1,s0,dlow,hp,dt,d0,so2,q0z0,q2z3x1,q6z1,q7z0,q8z0]
         .linarith only[hf,ii,bi,en,eqL,eqC,c1,a1,s0,dlow,hp,dt,so2,q0z0,q2z3x0,q2z3x1,q2z3x2,q6z1,q7z0,q8z1]
        .linarith only[hf,ii,bi,vn,en,eqC,c1,a0,b1,s0,dlow,hp,dt,d0,so2,q0z0,q2z3x0,q2z3x1,q7z1]
  .rcases gp with q2z0|⟨q2z1x0,q2z1x1,q2z1x2,q2z1x3⟩|⟨q2z2x0,q2z2x1,q2z2x2,q2z2x3⟩|⟨q2z3x0,q2z3x1,q2z3x2⟩
   .rcases q1z1x3 with q3z0|q3z1
    .rcases q1z1x2 with q4z0|⟨q4z1x0,q4z1x1,q4z1x2⟩
     .linarith only[hf,ii,bi,en,kn,cn,eqL,s0,hp,dt,det,so2,q0z0,q1z1x0,q2z0,q3z0,q4z0]
     .linarith only[hf,ii,bi,iv,en,cn,eqL,s0,hp,dt,d0,so2,q0z0,q2z0,q3z0,q4z1x0,q4z1x1]
    .rcases q1z1x1 with q4z0|q4z1
     .linarith only[hf,ii,bi,en,kn,so,cn,eqL,s0,hp,dt,so2,q0z0,q1z1x0,q2z0,q3z1,q4z0]
     .linarith only[hf,ii,bi,en,rn,so,cn,eqL,s0,hp,dt,so2,q0z0,q1z1x0,q2z0,q3z1,q4z1]
   .rcases q1z1x3 with q3z0|q3z1
    .rcases q1z1x2 with q4z0|⟨q4z1x0,q4z1x1,q4z1x2⟩
     .linarith only[hf,ii,bi,en,kn,so,cn,eqL,s0,hp,dt,so2,q0z0,q1z1x0,q2z1x0,q3z0,q4z0]
     .linarith only[hf,ii,bi,iv,en,so,cn,eqL,s0,hp,dt,so2,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x1]
    .rcases q1z1x1 with q4z0|q4z1
     .linarith only[hf,ii,bi,en,kn,so,cn,eqL,s0,hp,dt,so2,q0z0,q1z1x0,q2z1x0,q3z1,q4z0]
     .linarith only[hf,ii,bi,en,rn,kn,so,cn,eqL,s0,hp,dt,so2,q0z0,q2z1x0,q3z1,q4z1]
   .rcases q2z2x3 with q3z0|q3z1
    .rcases gl with q4z0|q4z1
     .linarith only[hf,ii,bi,vn,en,rn,so,cn,s0,hp,dt,so2,q0z0,q2z2x0,q2z2x1,q4z0]
     .linarith only[hf,ii,bi,vn,en,rn,so,an,cn,a0,nlo,hp,dt,q0z0,q2z2x0,q3z0,q4z1]
    .rcases gl with q4z0|q4z1
     .linarith only[hf,ii,bi,vn,en,rn,so,cn,s0,hp,dt,so2,q0z0,q2z2x0,q2z2x1,q4z0]
     .rcases ugX N (0) with q5z0|q5z1
      .linarith only[hf,ii,bi,vn,en,so,c1,nlo,s0,hp,dt,so2,q0z0,q2z2x0,q3z1,q4z1,q5z0]
      .rcases size with q6z0|q6z1|⟨q6z2x0,q6z2x1⟩
       .linarith only[q4z1,q6z0]
       .linarith only[hf,ii,bi,en,rn,kn,so,cn,nlo,s0,hp,dt,so2,q0z0,q2z2x0,q5z1,q6z1]
       .linarith only[hf,ii,bi,en,rn,kn,so,nlo,s0,hp,dt,so2,q0z0,q2z2x0,q3z1,q6z2x0,q6z2x1]
   .rcases q1z1x3 with q3z0|q3z1
    .rcases gl with q4z0|q4z1
     .linarith only[hf,ii,bi,vn,en,so,cn,eqL,s0,hp,dt,so2,q0z0,q1z1x0,q2z3x1,q3z0,q4z0]
     .linarith only[hf,ii,bi,en,so,an,eqL,c1,b1,s0,dlow,hp,dt,so2,q0z0,q1z1x0,q2z3x0,q3z0,q4z1]
    .linarith only[hf,ii,bi,en,kn,so,an,cn,eqL,gn,s0,hp,dt,so2,q0z0,q1z1x0,q2z3x0,q3z1]
 .rcases zz with q1z0|⟨q1z1x0,q1z1x1,q1z1x2,q1z1x3⟩
  .linarith only[q0z1x0,q1z0]
  .rcases gp with q2z0|⟨q2z1x0,q2z1x1,q2z1x2,q2z1x3⟩|⟨q2z2x0,q2z2x1,q2z2x2,q2z2x3⟩|⟨q2z3x0,q2z3x1,q2z3x2⟩
   .rcases q1z1x3 with q3z0|q3z1
    .linarith only[hf,ii,bi,en,rn,an,cn,eqL,s0,hp,dt,af,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x5,q3z0]
    .linarith only[hf,ii,bi,en,rn,an,cn,eqL,s0,hp,dt,af,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x5,q3z1]
   .rcases q1z1x3 with q3z0|q3z1
    .linarith only[hf,ii,bi,en,rn,an,cn,eqL,s0,hp,dt,af,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x5,q3z0]
    .linarith only[hf,ii,bi,en,rn,an,cn,eqL,s0,hp,dt,af,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x5,q3z1]
   .linarith only[hf,ii,bi,en,rn,an,cn,s0,hp,dt,af,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x5,q2z2x1]
   .rcases q1z1x3 with q3z0|q3z1
    .linarith only[hf,ii,bi,en,rn,an,cn,eqL,s0,hp,dt,af,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x5,q3z0]
    .linarith only[hf,ii,bi,en,rn,an,cn,eqL,s0,hp,dt,af,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x5,q3z1]
theorem pay77_131_0 {i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H)
 (m:Moving77 i b v k r e w a g ds):
  0<=1544955347800117440890194786775*i-2492233244922202014384310422450*v+812315270204039148395823074050*k+433801352257061858796332137175*r+73716579080112758929121600400*e-585206919435852774636128511925*w+112561073129451837384458987575*(a-a%2)+179049284333833200438216974900*c-169834711948819105572076774850*g+1358677695590552844576614198800*D+4914438605340850595274773360*H-1034269887440470346149046565012*db-1319833201541213766121276811625*ds:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain ⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have nlo:2*N<=D:=by clear * - ii; dsimp only[N];omega
 have nhi:D<=2*N+1:=by clear * - ii; dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear * - ii; dsimp only[A];omega
 have a0:2*A<=a:=by clear * - ii; dsimp only[A];omega
 have a1:a<=2*A+1:=by clear * - ii; dsimp only[A];omega
 have eqG:g=16*G:=by clear * - gd;dsimp only[G];omega
 have eqC:c=32*C:=by clear * - hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear * - hc;clear * - hc;omega
 have c1:g<=c+16:=by clear * - hc;clear * - hc;omega
 have eqL:k-r+w=8*Lq:=by clear * - km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear * - ii; dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear * - ii; dsimp only[B];omega
 have er0:r-e=2*R:=by clear * - er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear * - ii; dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear * - ii; dsimp only[S];omega
 have dlow:2*B-Lq<=D:=by
  clear * - loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear * - pos an
  by_cases dp:0<ds
  .have ht:=(pos dp).2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear * - pos kn
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have so2:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear * - pos so
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have posV:ds=0\/v=0:=by
  clear * - pos d0
  by_cases dp:0<ds
  .exact Or.inr (pos dp).1
  .exact Or.inl (by omega)
 have posY:ds=0\/g=0\/e=i:=by
  clear * - pos gn d0
  by_cases dp:0<ds
  .by_cases gp:0<g
   .exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   .exact Or.inr (Or.inl (by omega))
  .exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear * - pos d0
  by_cases dp:0<ds
  .have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  .exact Or.inl (by omega)
 have src1:g=0\/i=0\/e=1:=by clear * - src ii iv vn gn;omega
 have av1:v=0\/a=1:=by clear * - av vn iv ii;omega
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear * - gn gd;clear * - gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear * - gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  .omega
  .omega
 have zlo:0<=Zh:=by clear * - en;dsimp only[Zh];split<;>omega
 have zhi:Zh<=e:=by clear * - en;dsimp only[Zh];split<;>omega
 have matchZ:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear * - gl;dsimp only[Zh];split<;>omega
 have zz:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear * - parts ii iv vn eqL gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  .refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   .obtain ⟨vr,vl,vn⟩:=three hv;omega
   .omega
  .omega
 have gp:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  .exact .inl gz
  .exact .inr (.inl ⟨q,by omega,t,u⟩)
  .dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  .exact .inr (.inr (.inr ⟨q,s,t⟩))
 have ax1:1 <= i \/ k<=13\/15<=k\/r<=10\/12<=r\/w<=20\/22<=w\/1<=a\/g<=15\/17<=g\/40<=H:=by clear * - ii an one;omega
 have ax2:1 <= i \/ k<=13\/15<=k\/r<=11\/13<=r\/w<=21\/23<=w\/a<=1\/3<=a\/g<=15\/17<=g\/30<=H:=by clear * - ii two;omega
 rw[eqA] at dt ⊢
 change 0<=1544955347800117440890194786775*i-2492233244922202014384310422450*v+812315270204039148395823074050*k+433801352257061858796332137175*r+73716579080112758929121600400*e-585206919435852774636128511925*w+112561073129451837384458987575*(2*A)+179049284333833200438216974900*c-169834711948819105572076774850*g+1358677695590552844576614198800*D+4914438605340850595274773360*H-1034269887440470346149046565012*db-1319833201541213766121276811625*ds
 by_contra! hn
 have hf:1544955347800117440890194786775*i-2492233244922202014384310422450*v+812315270204039148395823074050*k+433801352257061858796332137175*r+73716579080112758929121600400*e-585206919435852774636128511925*w+112561073129451837384458987575*(2*A)+179049284333833200438216974900*c-169834711948819105572076774850*g+1358677695590552844576614198800*D+4914438605340850595274773360*H-1034269887440470346149046565012*db-1319833201541213766121276811625*ds<= -1:=by clear * - hn;omega
 rcases raw with q0z0|⟨q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q0z1x6⟩
 .rcases zz with q1z0|⟨q1z1x0,q1z1x1,q1z1x2,q1z1x3⟩
  .rcases gp with q2z0|⟨q2z1x0,q2z1x1,q2z1x2,q2z1x3⟩|⟨q2z2x0,q2z2x1,q2z2x2,q2z2x3⟩|⟨q2z3x0,q2z3x1,q2z3x2⟩
   .linarith only[hf,q1z0,q2z0]
   .rcases vz with q3z0|q3z1|q3z2
    .rcases high with q4z0|⟨q4z1x0,q4z1x1,q4z1x2⟩
     .linarith only[hf,hp,dt,d0,ii,bn,en,cn,b1,s0,dlow,so2,q0z0,q1z0,q2z1x0,q3z0,q4z0]
     .rcases ugX Lq (1) with q5z0|q5z1
      .linarith only[hf,hp,dt,d0,ii,bn,en,c1,eqL,b1,s0,dlow,so2,q0z0,q1z0,q2z1x0,q3z0,q5z0]
      .rcases ugX B (0) with q6z0|q6z1
       .linarith only[hf,b1,q5z1,q6z0]
       .rcases ugX N (-1) with q7z0|q7z1
        .rcases ugX A (6) with q8z0|q8z1
         .rcases size with q9z0|q9z1
          .linarith only[hf,q1z0,q9z0]
          .rcases q9z1 with q10z0|⟨q10z1x0,q10z1x1⟩
           .rcases sh with q11z0|q11z1|q11z2|q11z3
            .linarith only[hf,hp,ii,en,cn,nhi,a1,eqL,dlow,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q6z1,q7z0,q10z0,q11z0]
            .linarith only[hf,hp,dt,ii,bn,en,so,cn,nhi,eqL,dlow,q0z0,q3z0,q6z1,q7z0,q8z0,q10z0,q11z1]
            .linarith only[hf,hp,dt,iv,en,cn,nhi,a1,eqL,dlow,q0z0,q1z0,q3z0,q4z1x0,q6z1,q7z0,q8z0,q11z2]
            .rcases ugX A (3) with q12z0|q12z1
             .linarith only[hf,hp,dt,ii,en,cn,nhi,a1,eqL,dlow,q0z0,q2z1x0,q3z0,q4z1x0,q6z1,q7z0,q10z0,q12z0]
             .rcases ugX Lq (3) with q13z0|q13z1
              .rcases posY with q14z0|q14z1|q14z2
               .linarith only[hf,hp,ii,en,cn,nhi,a1,eqL,dlow,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q6z1,q7z0,q10z0,q14z0]
               .linarith only[hf,q1z0,q14z1]
               .rcases ugX S (0) with q15z0|q15z1
                .rcases ugX w (25) with q16z0|q16z1
                 .linarith only[hf,hp,ii,cn,nhi,eqL,s1,dlow,q0z0,q1z0,q2z1x0,q3z0,q6z1,q7z0,q12z1,q14z2,q15z0,q16z0]
                 .rcases ugX A (4) with q17z0|q17z1
                  .linarith only[hf,a1,q2z1x0,q4z1x0,q10z0,q16z1,q17z0]
                  .rcases ugX R (7) with q18z0|q18z1
                   .linarith only[hf,eu,er0,q1z0,q2z1x0,q18z0]
                   .rcases ugX ds (0) with q19z0|q19z1
                    .linarith only[hf,hp,ii,cn,nhi,eqL,er0,dlow,q0z0,q3z0,q4z1x2,q6z1,q7z0,q10z0,q14z2,q17z1,q18z1,q19z0]
                    .rcases src1 with q20z0|q20z1|q20z2
                     .linarith only[hf,q1z0,q20z0]
                     .linarith only[hf,hp,bn,cn,eqL,dlow,so2,q0z0,q6z1,q10z0,q13z0,q14z2,q15z0,q16z1,q17z1,q19z1,q20z1]
                     .linarith only[hf,hp,bn,cn,nhi,a1,eqL,dlow,so2,q0z0,q3z0,q4z1x0,q6z1,q7z0,q10z0,q11z3,q14z2,q15z0,q19z1,q20z2]
                .linarith only[hf,hp,ii,bn,cn,a1,eqL,s0,dlow,so2,q0z0,q3z0,q4z1x0,q6z1,q10z0,q11z3,q12z1,q14z2,q15z1]
              .linarith only[hf,hp,ii,bn,en,a1,c1,eqL,b1,s0,dlow,so2,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q11z3,q13z1]
           .linarith only[hf,hp,dt,ii,bn,en,a1,c1,b1,s0,dlow,so2,q0z0,q2z1x0,q3z0,q4z1x0,q8z0,q10z1x0]
         .linarith only[hf,hp,dt,bn,iv,en,a0,c1,b1,s0,dlow,so2,q0z0,q1z0,q3z0,q4z1x0,q4z1x2,q8z1]
        .linarith only[hf,hp,dt,ii,bn,en,nlo,a1,c1,s0,so2,q0z0,q1z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q7z1]
    .linarith only[hf,q1z0,q3z1]
    .rcases ugX R (7) with q4z0|q4z1
     .linarith only[hf,eu,er0,q1z0,q2z1x0,q4z0]
     .rcases posY with q5z0|q5z1|q5z2
      .rcases high with q6z0|⟨q6z1x0,q6z1x1,q6z1x2⟩
       .rcases ugX Lq (1) with q7z0|q7z1
        .rcases ugX v (0) with q8z0|q8z1
         .linarith only[hf,hp,dt,ii,bn,so,c1,eqL,b1,er0,dlow,q0z0,q1z0,q3z2,q4z1,q5z0,q7z0,q8z0]
         .rcases ugX w (15) with q9z0|q9z1
          .rcases ugX Lq (0) with q10z0|q10z1
           .linarith only[hf,hp,dt,ii,bn,iv,so,c1,eqL,b1,er0,dlow,q0z0,q1z0,q3z2,q4z1,q5z0,q10z0]
           .linarith only[hf,hp,dt,ii,iv,c1,eqL,b1,er0,dlow,q0z0,q1z0,q3z2,q4z1,q5z0,q9z0,q10z1]
          .linarith only[hf,hp,dt,bn,iv,so,c1,eqL,b1,dlow,q0z0,q1z0,q3z2,q5z0,q7z0,q8z1,q9z1]
        .linarith only[hf,hp,dt,ii,bn,iv,so,c1,eqL,b1,dlow,q0z0,q1z0,q3z2,q5z0,q6z0,q7z1]
       .rcases ugX B (1) with q9z0|q9z1
        .rcases ugX C (0) with q10z0|q10z1
         .rcases av1 with q11z0|q11z1
          .rcases ugX Lq (2) with q12z0|q12z1
           .linarith only[hf,hp,ii,bn,so,a1,eqC,c1,eqL,b1,er0,dlow,q0z0,q3z2,q4z1,q5z0,q6z1x0,q10z0,q11z0,q12z0]
           .linarith only[hf,hp,ii,a1,eqC,c1,eqL,b1,er0,dlow,q0z0,q3z2,q4z1,q5z0,q6z1x0,q6z1x2,q10z0,q11z0,q12z1]
          .rcases ugX Lq (1) with q12z0|q12z1
           .rcases ugX v (0) with q13z0|q13z1
            .linarith only[hf,hp,bn,iv,so,cn,a1,eqL,b1,dlow,q0z0,q1z0,q3z2,q5z0,q6z1x0,q11z1,q12z0,q13z0]
            .rcases ugX R (8) with q14z0|q14z1
             .linarith only[hf,bn,iv,eu,so,eqL,er0,q1z0,q6z1x0,q11z1,q12z0,q13z1,q14z0]
             .linarith only[hf,hp,ii,bn,iv,so,cn,a1,eqL,b1,er0,dlow,q0z0,q3z2,q5z0,q6z1x0,q11z1,q12z0,q14z1]
           .linarith only[hf,hp,ii,iv,a1,eqC,c1,eqL,b1,er0,dlow,q0z0,q3z2,q4z1,q5z0,q6z1x0,q10z0,q11z1,q12z1]
         .linarith only[hf,hp,dt,ii,bn,iv,so,an,eqC,eqL,b1,dlow,q0z0,q1z0,q3z2,q5z0,q6z1x0,q9z0,q10z1]
        .linarith only[hf,hp,ii,bn,iv,so,a1,c1,eqL,b1,dlow,q0z0,q2z1x0,q3z2,q5z0,q6z1x0,q6z1x2,q9z1]
      .linarith only[hf,q1z0,q5z1]
      .rcases high with q6z0|⟨q6z1x0,q6z1x1,q6z1x2⟩
       .linarith only[hf,hp,dt,d0,bn,iv,cn,b1,s0,dlow,so2,q0z0,q1z0,q2z1x0,q3z2,q5z2,q6z0]
       .rcases ugX Lq (2) with q7z0|q7z1
        .linarith only[hf,hp,dt,bn,iv,a1,c1,eqL,b1,er0,s0,dlow,so2,q0z0,q2z1x0,q3z2,q4z1,q5z2,q6z1x0,q7z0]
        .rcases ugX A (4) with q8z0|q8z1
         .linarith only[hf,hp,dt,bn,iv,a1,c1,eqL,b1,s0,dlow,so2,q0z0,q2z1x0,q3z2,q5z2,q6z1x0,q7z1,q8z0]
         .rcases size with q9z0|q9z1
          .linarith only[hf,q1z0,q9z0]
          .rcases q9z1 with q10z0|⟨q10z1x0,q10z1x1⟩
           .rcases sh with q11z0|q11z1|q11z2|q11z3
            .linarith only[hf,hp,bn,iv,so,a1,c1,b1,er0,dlow,q0z0,q3z2,q4z1,q5z2,q6z1x0,q6z1x2,q10z0,q11z0]
            .linarith only[hf,hp,dt,bn,iv,a0,c1,eqL,b1,s0,dlow,so2,q0z0,q1z0,q3z2,q5z2,q6z1x0,q7z1,q11z1]
            .linarith only[hf,hp,dt,bn,iv,a1,c1,b1,s0,dlow,so2,q0z0,q1z0,q2z1x3,q3z2,q5z2,q6z1x0,q11z2]
            .rcases ugX S (0) with q12z0|q12z1
             .linarith only[hf,hp,bn,iv,a1,c1,b1,er0,s0,dlow,so2,q0z0,q3z2,q4z1,q5z2,q6z1x0,q6z1x2,q10z0,q12z0]
             .linarith only[hf,hp,bn,iv,c1,b1,er0,s0,dlow,so2,q0z0,q1z0,q3z2,q4z1,q5z2,q8z1,q11z3,q12z1]
           .linarith only[hf,hp,dt,bn,iv,a1,c1,b1,s0,dlow,so2,q0z0,q2z1x0,q2z1x3,q3z2,q5z2,q6z1x0,q10z1x0]
   .rcases q2z2x3 with q4z0|q4z1
    .linarith only[hf,hp,dt,ii,bn,iv,en,rn,so,nlo,a0,c1,s0,so2,q0z0,q1z0,q2z2x0,q4z0]
    .rcases vz with q6z0|q6z1|q6z2
     .rcases ugX N (0) with q7z0|q7z1
      .linarith only[hf,hp,dt,bn,iv,en,so,nlo,c1,s0,so2,q0z0,q1z0,q2z2x0,q4z1,q6z0,q7z0]
      .linarith only[hf,hp,dt,ii,bn,en,rn,so,nlo,c1,s0,so2,q0z0,q1z0,q2z2x0,q6z0,q7z1]
     .linarith only[hf,q1z0,q6z1]
     .rcases ugX N (0) with q9z0|q9z1
      .linarith only[hf,hp,dt,ii,bn,iv,so,nlo,c1,s0,so2,q0z0,q1z0,q2z2x0,q4z1,q6z2,q9z0]
      .rcases q2z2x2 with q10z0|q10z1
       .linarith only[hf,hp,dt,ii,bn,rn,so,nlo,c1,s0,so2,q0z0,q1z0,q2z2x0,q6z2,q9z1,q10z0]
       .linarith only[hf,hp,dt,ii,bn,iv,so,nlo,c1,s0,so2,q0z0,q1z0,q2z2x0,q6z2,q9z1,q10z1]
   .rcases ugX Lq (0) with q3z0|q3z1
    .linarith only[hf,hp,dt,ii,bn,iv,en,so,a0,c1,eqL,b1,s0,dlow,det,q0z0,q1z0,q2z3x0,q3z0]
    .rcases ugX w (15) with q4z0|q4z1
     .linarith only[hf,hp,dt,ii,iv,en,an,a0,c1,eqL,b1,dlow,q0z0,q1z0,q2z3x0,q3z1,q4z0]
     .rcases vz with q5z0|q5z1|q5z2
      .rcases src1 with q6z0|q6z1|q6z2
       .linarith only[hf,q1z0,q6z0]
       .rcases ugX Lq (2) with q7z0|q7z1
        .rcases size with q8z0|q8z1
         .linarith only[hf,q1z0,q8z0]
         .rcases ugX B (0) with q9z0|q9z1
          .linarith only[hf,hp,dt,d0,bn,en,c1,eqL,b1,s0,dlow,so2,q0z0,q1z0,q4z1,q6z1,q9z0]
          .rcases ugX r (12) with q10z0|q10z1
           .linarith only[hf,dt,d0,bn,vn,so,a0,eqL,q1z0,q2z3x0,q6z1,q7z0,q10z0]
           .rcases ugX D (0) with q11z0|q11z1
            .rcases ugX k (9) with q12z0|q12z1
             .linarith only[hf,bn,vn,so,eqL,dlow,q6z1,q9z1,q10z1,q11z0,q12z0]
             .rcases ugX A (0) with q13z0|q13z1
              .rcases ugX R (6) with q14z0|q14z1
               .linarith only[hf,hp,dt,ii,eu,c1,eqL,er0,dlow,q0z0,q1z0,q5z0,q7z0,q9z1,q12z1,q13z0,q14z0]
               .rcases q8z1 with q15z0|⟨q15z1x0,q15z1x1⟩
                .linarith only[hf,hp,dt,ii,en,a1,c1,eqL,er0,dlow,q0z0,q2z3x0,q5z0,q9z1,q12z1,q13z0,q14z1,q15z0]
                .linarith only[hf,hp,dt,bn,en,so,an,c1,eqL,dlow,q0z0,q2z3x0,q5z0,q6z1,q7z0,q9z1,q13z0,q15z1x0]
              .linarith only[hf,hp,ii,bn,en,a0,c1,eqL,s0,dlow,so2,q0z0,q1z0,q2z3x0,q5z0,q7z0,q9z1,q12z1,q13z1]
            .linarith only[hf,hp,dt,d0,ii,bn,en,c1,eqL,s0,so2,q0z0,q1z0,q5z0,q7z0,q10z1,q11z1]
        .rcases size with q8z0|q8z1
         .linarith only[hf,q1z0,q8z0]
         .rcases ugX w (20) with q9z0|q9z1
          .linarith only[hf,hp,dt,d0,ii,en,cn,a0,eqL,b1,dlow,q0z0,q1z0,q2z3x0,q5z0,q7z1,q9z0]
          .rcases ugX R (5) with q10z0|q10z1
           .rcases q8z1 with q11z0|⟨q11z1x0,q11z1x1⟩
            .rcases ax1 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10
             .linarith only[hf,q6z1,q12z0]
             .linarith only[hf,dt,d0,a0,eqL,er0,q2z3x0,q2z3x2,q6z1,q7z1,q10z0,q11z0,q12z1]
             .linarith only[hf,hp,dt,ii,eu,a0,c1,b1,er0,dlow,q0z0,q2z3x0,q2z3x2,q5z0,q10z0,q11z0,q12z2]
             .linarith only[hf,en,an,q1z0,q2z3x0,q2z3x2,q6z1,q12z3]
             .linarith only[hf,eu,er0,q10z0,q12z4]
             .linarith only[hf,q9z1,q12z5]
             .linarith only[hf,eu,er0,q2z3x2,q6z1,q10z0,q11z0,q12z6]
             .linarith only[hf,eu,er0,q1z0,q2z3x0,q2z3x2,q6z1,q10z0,q12z7]
             .linarith only[hf,q1z0,q12z8]
             .linarith only[hf,dt,d0,vn,eu,a0,er0,q2z3x0,q2z3x1,q6z1,q10z0,q12z9]
             .rcases ugX w (21) with q13z0|q13z1
              .linarith only[hf,dt,d0,ii,a0,c1,eqL,b1,er0,dlow,q0z0,q1z0,q2z3x0,q5z0,q7z1,q10z0,q12z10,q13z0]
              .linarith only[hf,eu,er0,q2z3x2,q6z1,q10z0,q11z0,q13z1]
            .linarith only[hf,dt,d0,vn,eu,a0,er0,q2z3x0,q2z3x1,q6z1,q10z0,q11z1x0]
           .rcases sh with q11z0|q11z1|q11z2|q11z3
            .rcases ugX w (21) with q12z0|q12z1
             .linarith only[hf,hp,dt,ii,en,c1,eqL,b1,er0,dlow,q0z0,q1z0,q5z0,q7z1,q10z1,q11z0,q12z0]
             .rcases q8z1 with q13z0|⟨q13z1x0,q13z1x1⟩
              .rcases ugX A (0) with q14z0|q14z1
               .linarith only[hf,en,a1,er0,q2z3x0,q10z1,q12z1,q13z0,q14z0]
               .rcases ugX k (13) with q15z0|q15z1
                .linarith only[hf,en,a0,eqL,q2z3x0,q2z3x2,q6z1,q7z1,q13z0,q14z1,q15z0]
                .rcases ugX A (4) with q16z0|q16z1
                 .rcases ugX Lq (3) with q17z0|q17z1
                  .rcases ugX A (1) with q22z0|q22z1
                   .rcases ugX R (6) with q23z0|q23z1
                    .rcases ugX e (0) with q24z0|q24z1
                     .rcases ax2 with q25z0|q25z1|q25z2|q25z3|q25z4|q25z5|q25z6|q25z7|q25z8|q25z9|q25z10|q25z11
                      .linarith only[hf,q6z1,q25z0]
                      .linarith only[hf,q15z1,q25z1]
                      .linarith only[hf,eqL,er0,q12z1,q17z0,q23z0,q24z0,q25z2]
                      .linarith only[hf,en,er0,q10z1,q25z3]
                      .linarith only[hf,er0,q23z0,q24z0,q25z4]
                      .linarith only[hf,q12z1,q25z5]
                      .linarith only[hf,eqL,er0,q15z1,q17z0,q23z0,q24z0,q25z6]
                      .linarith only[hf,en,er0,q2z3x0,q10z1,q12z1,q13z0,q25z7]
                      .linarith only[hf,eqL,er0,q1z0,q2z3x0,q15z1,q17z0,q23z0,q24z0,q25z8]
                      .linarith only[hf,q1z0,q25z9]
                      .linarith only[hf,q13z0,q25z10]
                      .linarith only[hf,ii,c1,eqL,b1,er0,dlow,q0z0,q1z0,q5z0,q11z0,q14z1,q15z1,q17z0,q23z0,q24z0,q25z11]
                     .linarith only[hf,hp,ii,a1,c1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z0,q7z1,q10z1,q11z0,q13z0,q22z0,q24z1]
                    .linarith only[hf,en,a1,er0,q2z3x0,q12z1,q13z0,q22z0,q23z1]
                   .rcases ugX R (6) with q23z0|q23z1
                    .linarith only[hf,hp,ii,eu,c1,eqL,b1,er0,dlow,q0z0,q1z0,q5z0,q11z0,q15z1,q17z0,q22z1,q23z0]
                    .rcases ugX A (2) with q24z0|q24z1
                     .linarith only[hf,hp,ii,en,a1,c1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z0,q7z1,q11z0,q13z0,q23z1,q24z0]
                     .rcases ugX R (7) with q25z0|q25z1
                      .rcases ugX e (0) with q26z0|q26z1
                       .linarith only[hf,hp,ii,c1,eqL,b1,er0,dlow,q0z0,q1z0,q5z0,q11z0,q15z1,q17z0,q24z1,q25z0,q26z0]
                       .linarith only[hf,hp,ii,a1,c1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z0,q11z0,q13z0,q15z1,q17z0,q23z1,q26z1]
                      .linarith only[hf,hp,ii,en,a1,c1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z0,q7z1,q11z0,q13z0,q16z0,q25z1]
                  .linarith only[hf,hp,ii,vn,en,a1,c1,eqL,b1,dlow,q0z0,q2z3x0,q2z3x1,q11z0,q13z0,q16z0,q17z1]
                 .linarith only[hf,hp,ii,en,a1,c1,b1,dlow,q0z0,q2z3x0,q2z3x2,q5z0,q11z0,q13z0,q15z1,q16z1]
              .rcases ugX A (2) with q14z0|q14z1
               .rcases ugX C (0) with q15z0|q15z1
                .linarith only[hf,en,a1,eqC,q2z3x0,q2z3x2,q6z1,q12z1,q13z1x1,q14z0,q15z0]
                .rcases ugX Lq (8) with q16z0|q16z1
                 .rcases ugX G (2) with q17z0|q17z1
                  .linarith only[hf,hp,dt,ii,bn,en,so,an,eqG,eqC,b1,dlow,q0z0,q2z3x0,q2z3x1,q5z0,q11z0,q15z1,q17z0]
                  .rcases ugX B (3) with q18z0|q18z1
                   .linarith only[hf,hp,dt,bn,en,so,an,eqG,eqC,eqL,b1,dlow,q0z0,q2z3x0,q5z0,q6z1,q11z0,q15z1,q17z1,q18z0]
                   .linarith only[hf,hp,dt,bn,en,so,an,eqG,eqC,eqL,dlow,q0z0,q2z3x0,q5z0,q6z1,q11z0,q15z1,q16z0,q17z1,q18z1]
                 .rcases ugX C (1) with q17z0|q17z1
                  .linarith only[hf,hp,ii,vn,en,a1,eqC,c1,eqL,b1,dlow,q0z0,q2z3x0,q2z3x1,q11z0,q14z0,q16z1,q17z0]
                  .linarith only[hf,hp,dt,ii,bn,en,so,an,eqC,c1,b1,dlow,q0z0,q2z3x0,q2z3x1,q5z0,q11z0,q17z1]
               .linarith only[hf,hp,bn,en,so,a0,b1,dlow,q0z0,q2z3x0,q2z3x2,q5z0,q6z1,q11z0,q13z1x1,q14z1]
            .linarith only[hf,hp,dt,ii,bn,en,a0,c1,eqL,b1,s0,dlow,so2,q0z0,q1z0,q2z3x0,q5z0,q7z1,q11z1]
            .linarith only[hf,hp,dt,bn,en,a1,c1,b1,s0,dlow,so2,q0z0,q1z0,q2z3x0,q2z3x1,q5z0,q6z1,q11z2]
            .rcases q8z1 with q12z0|⟨q12z1x0,q12z1x1⟩
             .rcases ugX A (0) with q13z0|q13z1
              .linarith only[hf,hp,dt,ii,en,cn,a1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z0,q7z1,q10z1,q12z0,q13z0]
              .rcases ugX Lq (3) with q14z0|q14z1
               .rcases ugX S (0) with q15z0|q15z1
                .rcases ugX H (29) with q16z0|q16z1
                 .rcases ugX R (8) with q18z0|q18z1
                  .rcases ugX A (4) with q19z0|q19z1
                   .rcases ugX R (7) with q20z0|q20z1
                    .rcases ugX ds (0) with q21z0|q21z1
                     .rcases ugX r (14) with q22z0|q22z1
                      .rcases ugX w (24) with q23z0|q23z1
                       .rcases ugX A (2) with q24z0|q24z1
                        .rcases ugX R (6) with q25z0|q25z1
                         .rcases ugX k (13) with q26z0|q26z1
                          .linarith only[hf,en,eqL,er0,q2z3x2,q6z1,q7z1,q10z1,q12z0,q26z0]
                          .rcases ugX A (1) with q27z0|q27z1
                           .rcases ugX e (0) with q28z0|q28z1
                            .rcases ax2 with q29z0|q29z1|q29z2|q29z3|q29z4|q29z5|q29z6|q29z7|q29z8|q29z9|q29z10|q29z11
                             .linarith only[hf,q6z1,q29z0]
                             .linarith only[hf,q26z1,q29z1]
                             .linarith only[hf,hp,ii,cn,eqL,b1,er0,dlow,q0z0,q5z0,q12z0,q13z1,q14z0,q21z0,q25z0,q28z0,q29z2]
                             .linarith only[hf,en,er0,q10z1,q29z3]
                             .linarith only[hf,er0,q25z0,q28z0,q29z4]
                             .linarith only[hf,hp,ii,en,cn,eqL,b1,er0,dlow,q0z0,q5z0,q7z1,q10z1,q12z0,q13z1,q21z0,q29z5]
                             .linarith only[hf,eqL,er0,q14z0,q25z0,q26z1,q28z0,q29z6]
                             .linarith only[hf,hp,ii,en,cn,eqL,b1,er0,s0,dlow,q0z0,q2z3x0,q5z0,q7z1,q10z1,q11z3,q12z0,q13z1,q29z7]
                             .linarith only[hf,eqL,er0,q1z0,q2z3x0,q14z0,q25z0,q26z1,q28z0,q29z8]
                             .linarith only[hf,q1z0,q29z9]
                             .linarith only[hf,q12z0,q29z10]
                             .linarith only[hf,q16z0,q29z11]
                            .linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z0,q7z1,q10z1,q12z0,q21z0,q27z0,q28z1]
                           .linarith only[hf,hp,ii,eu,cn,eqL,b1,er0,dlow,q0z0,q5z0,q12z0,q14z0,q21z0,q25z0,q26z1,q27z1]
                         .linarith only[hf,hp,ii,en,cn,a1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z0,q7z1,q12z0,q21z0,q24z0,q25z1]
                        .linarith only[hf,hp,ii,en,cn,a0,eqL,b1,dlow,q0z0,q1z0,q2z3x0,q5z0,q7z1,q21z0,q23z0,q24z1]
                       .linarith only[hf,en,q2z3x2,q6z1,q12z0,q22z0,q23z1]
                      .linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,q0z0,q2z3x0,q2z3x2,q5z0,q7z1,q12z0,q20z0,q21z0,q22z1]
                     .linarith only[hf,hp,ii,cn,a1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z0,q7z1,q11z3,q12z0,q15z0,q19z0,q20z0,q21z1]
                    .linarith only[hf,hp,ii,en,cn,a1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z0,q7z1,q11z3,q12z0,q15z0,q19z0,q20z1]
                   .rcases posY with q20z0|q20z1|q20z2
                    .linarith only[hf,hp,d0,ii,bn,vn,en,cn,a0,eqL,b1,dlow,so2,q0z0,q1z0,q2z3x0,q2z3x2,q5z0,q6z1,q7z1,q12z0,q14z0,q15z0,q19z1,q20z0]
                    .linarith only[hf,q1z0,q20z1]
                    .rcases ugX ds (0) with q21z0|q21z1
                     .linarith only[hf,hp,d0,ii,bn,vn,en,cn,a0,eqL,b1,dlow,so2,q0z0,q1z0,q2z3x0,q2z3x2,q5z0,q6z1,q7z1,q12z0,q14z0,q15z0,q19z1,q21z0]
                     .linarith only[hf,bn,vn,a0,eqL,er0,so2,q1z0,q2z3x0,q6z1,q14z0,q15z0,q18z0,q19z1,q20z2,q21z1]
                  .linarith only[hf,hp,d0,ii,bn,en,cn,a1,eqL,b1,er0,dlow,so2,q0z0,q2z3x0,q5z0,q12z0,q14z0,q15z0,q18z1]
                 .rcases ugX k (13) with q17z0|q17z1
                  .linarith only[hf,en,a0,eqL,q2z3x0,q2z3x2,q6z1,q7z1,q12z0,q13z1,q17z0]
                  .rcases ugX A (4) with q18z0|q18z1
                   .rcases ugX R (7) with q19z0|q19z1
                    .rcases ugX ds (0) with q20z0|q20z1
                     .rcases ugX A (2) with q21z0|q21z1
                      .rcases ugX R (6) with q22z0|q22z1
                       .rcases ugX e (0) with q23z0|q23z1
                        .linarith only[hf,ii,cn,eqL,b1,er0,dlow,q0z0,q5z0,q12z0,q13z1,q14z0,q16z1,q17z1,q20z0,q22z0,q23z0]
                        .linarith only[hf,ii,cn,a1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z0,q10z1,q12z0,q14z0,q16z1,q17z1,q20z0,q23z1]
                       .linarith only[hf,ii,en,cn,a1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z0,q7z1,q12z0,q16z1,q20z0,q21z0,q22z1]
                      .linarith only[hf,ii,cn,a1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z0,q12z0,q14z0,q16z1,q17z1,q19z0,q20z0,q21z1]
                     .linarith only[hf,ii,eu,cn,eqL,b1,er0,dlow,q0z0,q5z0,q7z1,q11z3,q12z0,q13z1,q15z0,q16z1,q19z0,q20z1]
                    .linarith only[hf,ii,en,cn,a1,eqL,b1,er0,s1,dlow,q0z0,q2z3x0,q5z0,q7z1,q12z0,q15z0,q16z1,q18z0,q19z1]
                   .rcases ugX ds (0) with q19z0|q19z1
                    .linarith only[hf,hp,ii,en,cn,a0,eqL,b1,dlow,q0z0,q1z0,q2z3x0,q2z3x2,q5z0,q7z1,q12z0,q14z0,q17z1,q18z1,q19z0]
                    .linarith only[hf,bn,en,cn,a0,eqL,b1,dlow,so2,q0z0,q1z0,q2z3x0,q5z0,q6z1,q14z0,q15z0,q16z1,q18z1,q19z1]
                .linarith only[hf,hp,ii,bn,en,cn,a1,eqL,b1,s0,dlow,so2,q0z0,q2z3x0,q5z0,q7z1,q11z3,q12z0,q15z1]
               .linarith only[hf,hp,ii,en,cn,a1,eqL,b1,s0,dlow,q0z0,q2z3x0,q2z3x2,q5z0,q11z3,q12z0,q13z1,q14z1]
             .rcases ugX C (0) with q14z0|q14z1
              .linarith only[hf,eqC,q12z1x0,q12z1x1,q14z0]
              .rcases ugX G (2) with q15z0|q15z1
               .linarith only[hf,hp,dt,ii,bn,en,so,an,eqG,eqC,b1,s0,dlow,so2,q0z0,q2z3x0,q2z3x1,q5z0,q14z1,q15z0]
               .rcases ugX B (3) with q16z0|q16z1
                .linarith only[hf,hp,dt,bn,en,so,a0,eqG,c1,eqL,b1,s0,dlow,so2,q0z0,q2z3x0,q5z0,q6z1,q15z1,q16z0]
                .rcases ugX Lq (8) with q17z0|q17z1
                 .linarith only[hf,hp,dt,d0,ii,bn,en,so,eqG,c1,eqL,s0,dlow,q0z0,q5z0,q11z3,q15z1,q16z1,q17z0]
                 .rcases ugX C (1) with q18z0|q18z1
                  .linarith only[hf,hp,d0,ii,bn,en,so,a1,eqC,c1,eqL,b1,s0,dlow,q0z0,q2z3x0,q5z0,q11z3,q17z1,q18z0]
                  .linarith only[hf,hp,dt,d0,ii,bn,en,so,an,eqC,c1,b1,s0,dlow,q0z0,q2z3x0,q5z0,q11z3,q18z1]
       .rcases ugX G (4) with q7z0|q7z1
        .rcases size with q8z0|q8z1
         .linarith only[hf,q1z0,q8z0]
         .rcases q8z1 with q9z0|⟨q9z1x0,q9z1x1⟩
          .rcases ugX B (0) with q10z0|q10z1
           .linarith only[hf,hp,dt,d0,bn,iv,an,cn,eqL,b1,s0,dlow,so2,q0z0,q1z0,q2z3x0,q5z0,q6z2,q10z0]
           .rcases ugX R (4) with q11z0|q11z1
            .linarith only[hf,dt,d0,vn,iv,eu,a0,er0,q1z0,q2z3x0,q2z3x2,q11z0]
            .rcases ugX Lq (3) with q12z0|q12z1
             .rcases ugX Lq (2) with q14z0|q14z1
              .rcases ugX R (5) with q15z0|q15z1
               .linarith only[hf,dt,d0,bn,vn,iv,eu,so,a0,eqL,er0,q1z0,q2z3x0,q14z0,q15z0]
               .rcases ugX A (0) with q16z0|q16z1
                .rcases ugX w (19) with q17z0|q17z1
                 .linarith only[hf,hp,dt,ii,cn,eqL,b0,er0,dlow,q0z0,q5z0,q6z2,q9z0,q10z1,q15z1,q16z0,q17z0]
                 .rcases ugX i (0) with q18z0|q18z1
                  .linarith only[hf,bn,vn,so,a1,eqL,q2z3x0,q9z0,q14z0,q16z0,q17z1,q18z0]
                  .linarith only[hf,hp,dt,cn,a1,eqL,b0,er0,dlow,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q15z1,q16z0,q18z1]
                .linarith only[hf,hp,bn,iv,so,cn,a0,eqL,s0,dlow,so2,q0z0,q1z0,q2z3x0,q5z0,q6z2,q10z1,q14z0,q16z1]
              .rcases ugX k (12) with q15z0|q15z1
               .linarith only[hf,vn,iv,an,eqL,q2z3x0,q2z3x2,q6z2,q9z0,q14z1,q15z0]
               .rcases sh with q16z0|q16z1|q16z2|q16z3
                .rcases ugX i (0) with q19z0|q19z1
                 .rcases ugX H (29) with q20z0|q20z1
                  .rcases ugX k (13) with q21z0|q21z1
                   .linarith only[hf,dt,d0,a0,eqL,q2z3x0,q2z3x2,q6z2,q9z0,q14z1,q19z0,q21z0]
                   .rcases ugX A (2) with q22z0|q22z1
                    .rcases ugX R (6) with q23z0|q23z1
                     .rcases ugX A (1) with q24z0|q24z1
                      .rcases ugX R (5) with q25z0|q25z1
                       .rcases ax1 with q26z0|q26z1|q26z2|q26z3|q26z4|q26z5|q26z6|q26z7|q26z8|q26z9|q26z10
                        .linarith only[hf,q19z0,q26z0]
                        .linarith only[hf,q21z1,q26z1]
                        .linarith only[hf,hp,dt,ii,eu,cn,eqL,er0,dlow,q0z0,q5z0,q9z0,q10z1,q12z0,q16z0,q25z0,q26z2]
                        .linarith only[hf,er0,q6z2,q11z1,q26z3]
                        .linarith only[hf,eu,er0,q25z0,q26z4]
                        .linarith only[hf,hp,dt,ii,cn,eqL,er0,dlow,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q16z0,q26z5]
                        .linarith only[hf,eu,eqL,er0,q12z0,q21z1,q25z0,q26z6]
                        .linarith only[hf,eu,eqL,er0,q1z0,q2z3x0,q12z0,q21z1,q25z0,q26z7]
                        .linarith only[hf,q1z0,q26z8]
                        .linarith only[hf,q9z0,q26z9]
                        .linarith only[hf,q20z0,q26z10]
                       .linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q24z0,q25z1]
                      .linarith only[hf,hp,ii,eu,cn,eqL,er0,dlow,q0z0,q5z0,q9z0,q10z1,q12z0,q16z0,q21z1,q23z0,q24z1]
                     .linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q22z0,q23z1]
                    .linarith only[hf,hp,ii,cn,eqL,dlow,q0z0,q2z3x2,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q21z1,q22z1]
                  .rcases ugX A (2) with q21z0|q21z1
                   .rcases ugX A (1) with q23z0|q23z1
                    .rcases ugX R (5) with q24z0|q24z1
                     .rcases ugX w (21) with q25z0|q25z1
                      .linarith only[hf,dt,ii,cn,eqL,er0,dlow,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q16z0,q20z1,q25z0]
                      .linarith only[hf,eu,er0,q2z3x2,q9z0,q19z0,q24z0,q25z1]
                     .linarith only[hf,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q20z1,q23z0,q24z1]
                    .rcases ugX w (23) with q24z0|q24z1
                     .linarith only[hf,ii,cn,a0,eqL,dlow,q0z0,q1z0,q2z3x0,q5z0,q6z2,q10z1,q14z1,q16z0,q20z1,q23z1,q24z0]
                     .linarith only[hf,a1,q2z3x0,q2z3x2,q6z2,q9z0,q19z0,q21z0,q24z1]
                   .linarith only[hf,ii,cn,a0,eqL,dlow,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q20z1,q21z1]
                 .linarith only[hf,hp,dt,cn,a1,eqL,dlow,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q12z0,q15z1,q16z0,q19z1]
                .linarith only[hf,hp,dt,ii,bn,rn,cn,eqL,s0,dlow,so2,q0z0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z1]
                .linarith only[hf,hp,bn,iv,cn,a1,eqL,s0,dlow,so2,q0z0,q1z0,q2z3x0,q4z1,q5z0,q6z2,q10z1,q12z0,q16z2]
                .rcases ugX S (0) with q17z0|q17z1
                 .rcases posY with q18z0|q18z1|q18z2
                  .rcases ugX R (5) with q20z0|q20z1
                   .rcases ugX w (21) with q21z0|q21z1
                    .rcases ax1 with q22z0|q22z1|q22z2|q22z3|q22z4|q22z5|q22z6|q22z7|q22z8|q22z9|q22z10
                     .linarith only[hf,hp,dt,cn,eqL,er0,dlow,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q18z0,q21z0,q22z0]
                     .linarith only[hf,eqL,er0,q6z2,q11z1,q14z1,q21z0,q22z1]
                     .linarith only[hf,hp,dt,ii,eu,cn,eqL,er0,dlow,q0z0,q5z0,q9z0,q10z1,q12z0,q18z0,q20z0,q22z2]
                     .linarith only[hf,er0,q6z2,q11z1,q22z3]
                     .linarith only[hf,eu,er0,q20z0,q22z4]
                     .linarith only[hf,hp,dt,ii,cn,eqL,er0,dlow,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q18z0,q22z5]
                     .linarith only[hf,q21z0,q22z6]
                     .linarith only[hf,eu,er0,q1z0,q2z3x0,q20z0,q21z0,q22z7]
                     .linarith only[hf,q1z0,q22z8]
                     .linarith only[hf,q9z0,q22z9]
                     .linarith only[hf,dt,ii,cn,eqL,er0,dlow,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q18z0,q21z0,q22z10]
                    .rcases ugX i (0) with q22z0|q22z1
                     .linarith only[hf,eu,er0,q2z3x2,q9z0,q20z0,q21z1,q22z0]
                     .linarith only[hf,hp,dt,eu,cn,eqL,er0,dlow,q0z0,q5z0,q9z0,q10z1,q12z0,q15z1,q18z0,q20z0,q22z1]
                   .rcases ugX i (0) with q21z0|q21z1
                    .rcases ugX A (1) with q22z0|q22z1
                     .linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q18z0,q20z1,q22z0]
                     .rcases ugX R (6) with q23z0|q23z1
                      .rcases ugX w (23) with q24z0|q24z1
                       .linarith only[hf,hp,ii,cn,eqL,er0,dlow,q0z0,q5z0,q6z2,q9z0,q10z1,q14z1,q18z0,q20z1,q22z1,q24z0]
                       .linarith only[hf,eu,er0,q2z3x2,q9z0,q21z0,q23z0,q24z1]
                      .linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q9z0,q10z1,q14z1,q18z0,q23z1]
                    .linarith only[hf,hp,dt,cn,a1,eqL,dlow,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q12z0,q15z1,q18z0,q21z1]
                  .linarith only[hf,q1z0,q18z1]
                  .rcases ugX ds (0) with q19z0|q19z1
                   .linarith only[hf,hp,dt,cn,a1,eqL,dlow,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q12z0,q15z1,q18z2,q19z0]
                   .linarith only[hf,hp,bn,cn,a1,eqL,dlow,so2,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z3,q17z0,q18z2,q19z1]
                 .linarith only[hf,hp,ii,bn,cn,a1,eqL,s0,dlow,so2,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z3,q17z1]
             .linarith only[hf,hp,dt,ii,bn,cn,a0,eqL,b1,s0,dlow,so2,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q9z0,q12z1]
          .rcases ugX C (0) with q10z0|q10z1
           .linarith only[hf,eqC,q9z1x0,q9z1x1,q10z0]
           .rcases ugX B (3) with q12z0|q12z1
            .rcases ugX G (2) with q13z0|q13z1
             .linarith only[hf,hp,dt,ii,bn,so,an,eqG,eqC,b1,s0,dlow,so2,q0z0,q2z3x0,q2z3x1,q5z0,q6z2,q10z1,q13z0]
             .linarith only[hf,hp,dt,bn,iv,so,an,eqG,eqC,eqL,b1,s0,dlow,so2,q0z0,q2z3x0,q5z0,q6z2,q10z1,q12z0,q13z1]
            .rcases ugX C (1) with q13z0|q13z1
             .linarith only[hf,hp,dt,d0,ii,bn,an,eqC,c1,eqL,s0,dlow,so2,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q12z1,q13z0]
             .linarith only[hf,hp,dt,d0,ii,bn,an,eqG,eqC,eqL,s0,dlow,so2,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q7z0,q12z1,q13z1]
        .linarith only[hf,hp,dt,d0,bn,iv,an,eqG,c1,b1,s0,dlow,so2,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q7z1]
      .linarith only[hf,q1z0,q5z1]
      .rcases ugX G (4) with q6z0|q6z1
       .rcases ugX C (1) with q7z0|q7z1
        .rcases av1 with q8z0|q8z1
         .rcases ugX B (3) with q9z0|q9z1
          .rcases sh with q10z0|q10z1|q10z2|q10z3
           .rcases ugX B (0) with q11z0|q11z1
            .linarith only[hf,hp,dt,bn,iv,so,an,c1,eqL,b1,dlow,q0z0,q1z0,q2z3x0,q5z2,q8z0,q10z0,q11z0]
            .rcases ugX R (4) with q12z0|q12z1
             .linarith only[hf,vn,iv,eu,an,er0,q1z0,q2z3x0,q2z3x2,q12z0]
             .rcases ugX Lq (3) with q13z0|q13z1
              .rcases size with q15z0|q15z1
               .linarith only[hf,q1z0,q15z0]
               .rcases q15z1 with q16z0|⟨q16z1x0,q16z1x1⟩
                .rcases ugX Lq (2) with q17z0|q17z1
                 .rcases ugX R (5) with q18z0|q18z1
                  .linarith only[hf,bn,vn,iv,eu,so,an,eqL,er0,q1z0,q2z3x0,q17z0,q18z0]
                  .rcases ugX w (19) with q19z0|q19z1
                   .linarith only[hf,hp,dt,ii,cn,eqL,b0,er0,dlow,q0z0,q5z2,q8z0,q10z0,q11z1,q16z0,q18z1,q19z0]
                   .rcases ugX i (0) with q20z0|q20z1
                    .rcases ugX A (0) with q21z0|q21z1
                     .linarith only[hf,bn,vn,so,a1,eqL,q2z3x0,q16z0,q17z0,q19z1,q20z0,q21z0]
                     .linarith only[hf,hp,bn,so,cn,eqL,dlow,q0z0,q5z2,q10z0,q11z1,q16z0,q17z0,q19z1,q20z0,q21z1]
                    .rcases ugX A (0) with q21z0|q21z1
                     .linarith only[hf,hp,cn,a1,eqL,b0,er0,dlow,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q16z0,q18z1,q20z1,q21z0]
                     .linarith only[hf,hp,bn,so,cn,a0,eqL,er0,dlow,q0z0,q1z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q17z0,q18z1,q21z1]
                 .rcases ugX R (5) with q20z0|q20z1
                  .rcases ugX H (29) with q21z0|q21z1
                   .rcases ugX A (0) with q22z0|q22z1
                    .rcases ugX i (0) with q23z0|q23z1
                     .rcases ax1 with q24z0|q24z1|q24z2|q24z3|q24z4|q24z5|q24z6|q24z7|q24z8|q24z9|q24z10
                      .linarith only[hf,q23z0,q24z0]
                      .linarith only[hf,eqL,er0,q2z3x2,q5z2,q12z1,q16z0,q17z1,q23z0,q24z1]
                      .linarith only[hf,hp,dt,ii,eu,cn,eqL,er0,dlow,q0z0,q8z0,q10z0,q11z1,q13z0,q16z0,q20z0,q24z2]
                      .linarith only[hf,er0,q5z2,q12z1,q24z3]
                      .linarith only[hf,eu,er0,q20z0,q24z4]
                      .linarith only[hf,hp,dt,ii,cn,eqL,er0,dlow,q0z0,q5z2,q8z0,q10z0,q11z1,q12z1,q16z0,q17z1,q24z5]
                      .linarith only[hf,eu,er0,q2z3x2,q16z0,q20z0,q23z0,q24z6]
                      .linarith only[hf,eu,er0,q1z0,q2z3x0,q2z3x2,q20z0,q23z0,q24z7]
                      .linarith only[hf,q1z0,q24z8]
                      .linarith only[hf,q16z0,q24z9]
                      .linarith only[hf,q21z0,q24z10]
                     .linarith only[hf,hp,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q12z1,q16z0,q17z1,q22z0,q23z1]
                    .linarith only[hf,vn,iv,eu,a0,er0,q1z0,q2z3x0,q2z3x2,q20z0,q22z1]
                   .rcases ugX A (0) with q22z0|q22z1
                    .rcases ugX i (0) with q23z0|q23z1
                     .rcases ugX w (21) with q24z0|q24z1
                      .linarith only[hf,dt,ii,cn,eqL,er0,dlow,q0z0,q5z2,q8z0,q10z0,q11z1,q12z1,q16z0,q17z1,q21z1,q24z0]
                      .linarith only[hf,eu,er0,q2z3x2,q16z0,q20z0,q23z0,q24z1]
                     .linarith only[hf,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q12z1,q16z0,q17z1,q21z1,q22z0,q23z1]
                    .linarith only[hf,vn,iv,eu,a0,er0,q1z0,q2z3x0,q2z3x2,q20z0,q22z1]
                  .rcases ugX A (2) with q21z0|q21z1
                   .rcases ugX R (6) with q22z0|q22z1
                    .rcases ugX w (23) with q23z0|q23z1
                     .rcases ugX A (1) with q24z0|q24z1
                      .linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q20z1,q24z0]
                      .linarith only[hf,hp,ii,cn,eqL,er0,dlow,q0z0,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q20z1,q23z0,q24z1]
                     .rcases ugX i (0) with q24z0|q24z1
                      .linarith only[hf,eu,er0,q2z3x2,q16z0,q22z0,q23z1,q24z0]
                      .linarith only[hf,hp,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q20z1,q21z0,q24z1]
                    .linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q21z0,q22z1]
                   .linarith only[hf,hp,ii,cn,a0,eqL,dlow,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q21z1]
                .linarith only[hf,hp,dt,bn,iv,so,an,c1,eqL,dlow,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q13z0,q16z1x0]
              .rcases size with q14z0|q14z1
               .linarith only[hf,q1z0,q14z0]
               .rcases q14z1 with q15z0|⟨q15z1x0,q15z1x1⟩
                .linarith only[hf,hp,ii,cn,a1,eqL,b1,dlow,q0z0,q2z3x0,q2z3x1,q2z3x2,q5z2,q8z0,q10z0,q13z1,q15z0]
                .rcases ugX C (0) with q16z0|q16z1
                 .linarith only[hf,eqC,q15z1x0,q15z1x1,q16z0]
                 .rcases ugX G (2) with q17z0|q17z1
                  .linarith only[hf,hp,dt,ii,bn,so,an,eqG,eqC,b1,dlow,q0z0,q2z3x0,q2z3x1,q5z2,q8z0,q10z0,q16z1,q17z0]
                  .linarith only[hf,hp,dt,bn,iv,so,an,eqG,eqC,eqL,b1,dlow,q0z0,q2z3x0,q5z2,q8z0,q9z0,q10z0,q16z1,q17z1]
           .linarith only[hf,hp,dt,ii,bn,so,a0,c1,b1,s0,dlow,so2,q0z0,q1z0,q2z3x0,q5z2,q8z0,q10z1]
           .linarith only[hf,hp,dt,bn,iv,a1,c1,eqL,b1,s0,dlow,so2,q0z0,q1z0,q2z3x0,q5z2,q8z0,q9z0,q10z2]
           .rcases ugX R (4) with q11z0|q11z1
            .linarith only[hf,d0,vn,iv,eu,an,er0,s0,q1z0,q2z3x0,q10z3,q11z0]
            .rcases ugX Lq (3) with q12z0|q12z1
             .rcases size with q13z0|q13z1
              .linarith only[hf,q1z0,q13z0]
              .rcases q13z1 with q14z0|⟨q14z1x0,q14z1x1⟩
               .rcases ugX B (0) with q15z0|q15z1
                .linarith only[hf,hp,dt,bn,iv,so,cn,a0,eqL,b1,s0,dlow,so2,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z0]
                .rcases ugX Lq (2) with q16z0|q16z1
                 .rcases ugX R (5) with q17z0|q17z1
                  .linarith only[hf,dt,d0,bn,vn,iv,eu,so,a0,eqL,er0,q1z0,q2z3x0,q16z0,q17z0]
                  .rcases ugX A (0) with q18z0|q18z1
                   .rcases ugX i (0) with q20z0|q20z1
                    .rcases ugX w (19) with q21z0|q21z1
                     .linarith only[hf,hp,dt,ii,an,cn,eqL,b0,dlow,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q18z0,q21z0]
                     .linarith only[hf,bn,vn,so,a1,eqL,q2z3x0,q14z0,q16z0,q18z0,q20z0,q21z1]
                    .linarith only[hf,hp,dt,cn,a1,eqL,b0,er0,dlow,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q17z1,q18z0,q20z1]
                   .linarith only[hf,hp,bn,iv,so,cn,a0,eqL,s0,dlow,so2,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z0,q18z1]
                 .rcases ugX S (0) with q18z0|q18z1
                  .rcases ugX w (20) with q20z0|q20z1
                   .linarith only[hf,hp,dt,ii,an,cn,a0,eqL,dlow,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z1,q20z0]
                   .rcases ax1 with q21z0|q21z1|q21z2|q21z3|q21z4|q21z5|q21z6|q21z7|q21z8|q21z9|q21z10
                    .rcases ugX k (12) with q22z0|q22z1
                     .linarith only[hf,d0,vn,iv,eqL,q2z3x2,q5z2,q10z3,q14z0,q16z1,q18z0,q22z0]
                     .rcases ugX ds (0) with q23z0|q23z1
                      .linarith only[hf,hp,dt,cn,a1,eqL,dlow,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q21z0,q22z1,q23z0]
                      .linarith only[hf,hp,bn,cn,a1,eqL,dlow,so2,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q21z0,q23z1]
                    .rcases ugX R (6) with q22z0|q22z1
                     .rcases ugX ds (0) with q23z0|q23z1
                      .rcases ugX i (0) with q24z0|q24z1
                       .linarith only[hf,eqL,er0,q2z3x2,q5z2,q11z1,q14z0,q16z1,q21z1,q24z0]
                       .rcases ugX k (12) with q25z0|q25z1
                        .linarith only[hf,vn,iv,eqL,er0,q2z3x2,q5z2,q11z1,q14z0,q16z1,q25z0]
                        .linarith only[hf,hp,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z2,q8z0,q11z1,q12z0,q14z0,q15z1,q23z0,q24z1,q25z1]
                      .linarith only[hf,vn,iv,eu,eqL,er0,q10z3,q16z1,q18z0,q21z1,q22z0,q23z1]
                     .linarith only[hf,vn,iv,eqL,er0,q2z3x2,q5z2,q14z0,q16z1,q21z1,q22z1]
                    .linarith only[hf,hp,ii,cn,a1,eqL,s1,dlow,q0z0,q2z3x0,q5z2,q8z0,q10z3,q12z0,q14z0,q15z1,q18z0,q21z2]
                    .linarith only[hf,er0,q5z2,q11z1,q21z3]
                    .rcases ugX R (5) with q23z0|q23z1
                     .linarith only[hf,eu,er0,q21z4,q23z0]
                     .rcases ugX A (1) with q24z0|q24z1
                      .linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q23z1,q24z0]
                      .rcases ugX R (6) with q26z0|q26z1
                       .rcases ugX ds (0) with q27z0|q27z1
                        .rcases ugX A (2) with q28z0|q28z1
                         .rcases ugX i (0) with q29z0|q29z1
                          .rcases ugX w (23) with q30z0|q30z1
                           .linarith only[hf,hp,ii,cn,eqL,er0,dlow,q0z0,q5z2,q8z0,q14z0,q15z1,q16z1,q23z1,q24z1,q27z0,q30z0]
                           .linarith only[hf,eu,er0,q2z3x2,q14z0,q26z0,q29z0,q30z1]
                          .linarith only[hf,hp,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q23z1,q27z0,q28z0,q29z1]
                         .linarith only[hf,hp,cn,a0,eqL,er0,dlow,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q26z0,q27z0,q28z1]
                        .linarith only[hf,vn,iv,eu,a0,er0,q1z0,q2z3x0,q10z3,q18z0,q24z1,q26z0,q27z1]
                       .rcases posY with q27z0|q27z1|q27z2
                        .linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q26z1,q27z0]
                        .linarith only[hf,q1z0,q27z1]
                        .rcases ugX ds (0) with q28z0|q28z1
                         .linarith only[hf,hp,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q26z1,q27z2,q28z0]
                         .linarith only[hf,hp,bn,cn,a1,eqL,dlow,so2,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q27z2,q28z1]
                    .linarith only[hf,q20z1,q21z5]
                    .rcases ugX R (7) with q22z0|q22z1
                     .rcases ugX ds (0) with q23z0|q23z1
                      .rcases ugX A (2) with q24z0|q24z1
                       .rcases ugX i (0) with q26z0|q26z1
                        .rcases ugX A (0) with q27z0|q27z1
                         .linarith only[hf,a1,q2z3x0,q2z3x2,q5z2,q14z0,q21z6,q26z0,q27z0]
                         .rcases ugX R (5) with q28z0|q28z1
                          .linarith only[hf,vn,eu,a0,er0,q1z0,q2z3x0,q2z3x1,q26z0,q27z1,q28z0]
                          .rcases ugX A (1) with q29z0|q29z1
                           .linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q23z0,q28z1,q29z0]
                           .rcases ugX w (23) with q30z0|q30z1
                            .linarith only[hf,hp,ii,cn,a0,eqL,dlow,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z1,q23z0,q29z1,q30z0]
                            .linarith only[hf,a1,q2z3x0,q2z3x2,q5z2,q14z0,q24z0,q26z0,q30z1]
                        .rcases ugX k (12) with q27z0|q27z1
                         .linarith only[hf,vn,iv,eqL,er0,q2z3x2,q5z2,q11z1,q14z0,q16z1,q27z0]
                         .linarith only[hf,hp,dt,cn,a1,eqL,dlow,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q23z0,q26z1,q27z1]
                       .linarith only[hf,hp,ii,cn,a0,eqL,dlow,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q23z0,q24z1]
                      .linarith only[hf,hp,ii,eu,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q22z0,q23z1]
                     .linarith only[hf,hp,ii,bn,cn,a1,eqL,er0,dlow,so2,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q12z0,q14z0,q15z1,q18z0,q22z1]
                    .rcases ugX A (5) with q22z0|q22z1
                     .rcases ugX R (7) with q23z0|q23z1
                      .rcases ugX A (4) with q24z0|q24z1
                       .rcases ugX ds (0) with q25z0|q25z1
                        .rcases ugX A (2) with q26z0|q26z1
                         .rcases ugX i (0) with q28z0|q28z1
                          .rcases ugX R (5) with q29z0|q29z1
                           .linarith only[hf,eu,er0,q1z0,q2z3x0,q2z3x2,q21z7,q28z0,q29z0]
                           .rcases ugX A (1) with q30z0|q30z1
                            .linarith only[hf,hp,ii,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q25z0,q29z1,q30z0]
                            .rcases ugX w (23) with q31z0|q31z1
                             .linarith only[hf,hp,ii,cn,a0,eqL,dlow,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z1,q25z0,q30z1,q31z0]
                             .linarith only[hf,a1,q2z3x0,q2z3x2,q5z2,q14z0,q26z0,q28z0,q31z1]
                          .rcases ugX k (12) with q29z0|q29z1
                           .linarith only[hf,vn,iv,eqL,q2z3x0,q2z3x2,q5z2,q14z0,q16z1,q21z7,q29z0]
                           .linarith only[hf,hp,dt,cn,a1,eqL,dlow,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q25z0,q28z1,q29z1]
                         .linarith only[hf,hp,ii,cn,a0,eqL,dlow,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q25z0,q26z1]
                        .linarith only[hf,hp,ii,cn,a1,eqL,dlow,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q24z0,q25z1]
                       .linarith only[hf,vn,iv,eu,a0,er0,q1z0,q2z3x0,q2z3x2,q23z0,q24z1]
                      .linarith only[hf,hp,ii,bn,cn,a1,eqL,er0,dlow,so2,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q18z0,q22z0,q23z1]
                     .linarith only[hf,hp,ii,bn,cn,a0,eqL,dlow,so2,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q12z0,q14z0,q15z1,q18z0,q22z1]
                    .linarith only[hf,q1z0,q21z8]
                    .linarith only[hf,q14z0,q21z9]
                    .rcases ugX A (5) with q22z0|q22z1
                     .rcases ugX R (7) with q23z0|q23z1
                      .rcases ugX ds (0) with q24z0|q24z1
                       .rcases ugX w (21) with q27z0|q27z1
                        .linarith only[hf,dt,ii,an,cn,eqL,dlow,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z1,q21z10,q24z0,q27z0]
                        .rcases ugX k (12) with q29z0|q29z1
                         .linarith only[hf,vn,iv,eqL,q2z3x2,q5z2,q14z0,q16z1,q27z1,q29z0]
                         .rcases ugX i (0) with q30z0|q30z1
                          .rcases ugX k (13) with q31z0|q31z1
                           .linarith only[hf,eqL,q2z3x2,q5z2,q14z0,q16z1,q27z1,q30z0,q31z0]
                           .linarith only[hf,ii,cn,a1,eqL,dlow,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q21z10,q24z0,q27z1,q31z1]
                          .linarith only[hf,dt,cn,a1,eqL,dlow,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q21z10,q24z0,q29z1,q30z1]
                       .linarith only[hf,ii,eu,cn,a1,eqL,er0,dlow,q0z0,q2z3x0,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q21z10,q23z0,q24z1]
                      .linarith only[hf,ii,cn,a1,eqL,er0,s1,dlow,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q18z0,q21z10,q22z0,q23z1]
                     .linarith only[hf,ii,bn,cn,a0,eqL,dlow,so2,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q12z0,q14z0,q15z1,q18z0,q21z10,q22z1]
                  .linarith only[hf,hp,ii,bn,cn,a1,eqL,s0,dlow,so2,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z1]
               .linarith only[hf,hp,dt,bn,iv,so,a0,c1,eqL,b1,s0,dlow,det,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z1x0]
             .rcases size with q13z0|q13z1
              .linarith only[hf,q1z0,q13z0]
              .rcases q13z1 with q14z0|⟨q14z1x0,q14z1x1⟩
               .linarith only[hf,hp,d0,ii,cn,a1,eqL,b1,s0,dlow,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q10z3,q12z1,q14z0]
               .rcases ugX C (0) with q15z0|q15z1
                .linarith only[hf,eqC,q14z1x0,q14z1x1,q15z0]
                .rcases ugX G (2) with q16z0|q16z1
                 .linarith only[hf,hp,dt,ii,bn,so,a0,eqG,eqC,b1,s0,dlow,so2,q0z0,q2z3x0,q2z3x1,q5z2,q8z0,q15z1,q16z0]
                 .linarith only[hf,hp,dt,bn,iv,so,a0,eqG,eqC,eqL,b1,s0,dlow,so2,q0z0,q2z3x0,q5z2,q8z0,q9z0,q15z1,q16z1]
          .linarith only[hf,hp,dt,d0,ii,bn,eqC,c1,eqL,s0,dlow,so2,q0z0,q2z3x1,q2z3x2,q5z2,q7z0,q8z0,q9z1]
         .rcases ugX B (3) with q9z0|q9z1
          .rcases ugX G (2) with q11z0|q11z1
           .rcases ugX Lq (5) with q12z0|q12z1
            .rcases ugX A (0) with q13z0|q13z1
             .rcases ugX C (0) with q14z0|q14z1
              .rcases ugX Lq (1) with q15z0|q15z1
               .rcases ugX v (0) with q16z0|q16z1
                .linarith only[hf,hp,dt,bn,iv,so,cn,eqL,b1,dlow,q0z0,q1z0,q2z3x0,q5z2,q8z1,q13z0,q15z0,q16z0]
                .linarith only[hf,bn,iv,so,eqC,c1,eqL,q2z3x0,q4z1,q8z1,q14z0,q15z0,q16z1]
               .rcases ugX B (0) with q16z0|q16z1
                .linarith only[hf,b1,q15z1,q16z0]
                .rcases ugX R (6) with q17z0|q17z1
                 .rcases ugX Lq (2) with q19z0|q19z1
                  .rcases ugX R (5) with q20z0|q20z1
                   .linarith only[hf,bn,vn,iv,eu,so,eqL,er0,q1z0,q2z3x0,q8z1,q19z0,q20z0]
                   .rcases ugX i (0) with q21z0|q21z1
                    .linarith only[hf,bn,vn,eu,so,eqL,er0,q1z0,q2z3x0,q8z1,q17z0,q19z0,q21z0]
                    .linarith only[hf,hp,dt,iv,eqC,c1,eqL,er0,dlow,q0z0,q2z3x0,q5z2,q8z1,q13z0,q14z0,q15z1,q16z1,q20z1,q21z1]
                  .rcases ugX R (5) with q20z0|q20z1
                   .rcases ugX i (0) with q21z0|q21z1
                    .linarith only[hf,eu,er0,q1z0,q2z3x0,q2z3x2,q8z1,q20z0,q21z0]
                    .rcases ugX R (4) with q22z0|q22z1
                     .linarith only[hf,vn,iv,eu,er0,q1z0,q2z3x0,q2z3x1,q8z1,q22z0]
                     .linarith only[hf,hp,dt,iv,eqC,c1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z2,q8z1,q13z0,q14z0,q19z1,q21z1,q22z1]
                   .linarith only[hf,hp,dt,ii,iv,eqC,c1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z2,q8z1,q13z0,q14z0,q19z1,q20z1]
                 .linarith only[hf,hp,dt,ii,iv,eqC,c1,eqL,b1,er0,dlow,q0z0,q2z3x0,q5z2,q8z1,q13z0,q14z0,q15z1,q17z1]
              .linarith only[hf,hp,dt,ii,bn,iv,so,eqC,c0,eqL,b1,dlow,q0z0,q2z3x0,q5z2,q8z1,q12z0,q13z0,q14z1]
             .linarith only[hf,a0,q8z1,q13z1]
            .linarith only[hf,hp,dt,ii,vn,a0,eqG,c1,eqL,b1,dlow,q0z0,q2z3x0,q2z3x1,q5z2,q8z1,q11z0,q12z1]
           .linarith only[hf,hp,dt,ii,bn,iv,so,a0,eqG,c1,eqL,b1,dlow,q0z0,q2z3x0,q5z2,q8z1,q9z0,q11z1]
          .linarith only[hf,hp,dt,d0,ii,bn,eqC,c1,eqL,s0,dlow,so2,q0z0,q2z3x0,q2z3x1,q2z3x2,q5z2,q7z0,q8z1,q9z1]
        .linarith only[hf,hp,dt,d0,ii,bn,iv,an,eqG,eqC,b1,s0,dlow,so2,q0z0,q2z3x0,q2z3x1,q5z2,q6z0,q7z1]
       .linarith only[hf,hp,dt,d0,ii,bn,iv,an,eqG,c1,b1,s0,dlow,so2,q0z0,q2z3x0,q2z3x1,q5z2,q6z1]
  .rcases av1 with q2z0|q2z1
   .rcases q1z1x3 with q3z0|q3z1
    .rcases gp with q4z0|⟨q4z1x0,q4z1x1,q4z1x2,q4z1x3⟩|⟨q4z2x0,q4z2x1,q4z2x2,q4z2x3⟩|⟨q4z3x0,q4z3x1,q4z3x2⟩
     .linarith only[hf,hp,dt,d0,ii,bn,en,rn,cn,eqL,s0,so2,q0z0,q1z1x0,q2z0,q3z0,q4z0]
     .linarith only[hf,hp,dt,d0,ii,bn,en,cn,eqL,s0,so2,q0z0,q1z1x0,q2z0,q3z0,q4z1x0]
     .rcases gl with q5z0|q5z1
      .linarith only[hf,hp,dt,d0,ii,bn,en,rn,cn,eqL,s0,so2,q0z0,q1z1x0,q2z0,q3z0,q5z0]
      .rcases q4z2x3 with q6z0|q6z1
       .linarith only[hf,hp,dt,d0,bn,en,cn,nlo,a0,s0,so2,q0z0,q1z1x0,q2z0,q4z2x0,q4z2x1,q5z1,q6z0]
       .rcases ugX N (0) with q7z0|q7z1
        .linarith only[hf,hp,dt,d0,bn,iv,en,cn,nlo,s0,so2,q0z0,q2z0,q4z2x0,q5z1,q6z1,q7z0]
        .linarith only[hf,hp,dt,d0,ii,bn,en,rn,cn,nlo,c1,s0,so2,q0z0,q2z0,q4z2x0,q7z1]
     .linarith only[hf,hp,dt,d0,ii,bn,en,cn,a0,eqL,s0,so2,q0z0,q1z1x0,q2z0,q3z0,q4z3x0]
    .rcases gl with q4z0|q4z1
     .linarith only[hf,hp,dt,d0,ii,bn,en,rn,kn,cn,eqL,s0,so2,q0z0,q2z0,q3z1,q4z0]
     .rcases gp with q5z0|⟨q5z1x0,q5z1x1,q5z1x2,q5z1x3⟩|⟨q5z2x0,q5z2x1,q5z2x2,q5z2x3⟩|⟨q5z3x0,q5z3x1,q5z3x2⟩
      .linarith only[hf,q4z1,q5z0]
      .linarith only[hf,hp,dt,d0,ii,bn,en,kn,cn,eqL,s0,so2,q0z0,q2z0,q3z1,q4z1,q5z1x0]
      .rcases q5z2x3 with q6z0|q6z1
       .linarith only[hf,hp,dt,d0,bn,en,kn,cn,nlo,a0,s0,so2,q0z0,q2z0,q4z1,q5z2x0,q5z2x1,q6z0]
       .rcases ugX N (0) with q7z0|q7z1
        .linarith only[hf,hp,dt,d0,bn,iv,en,cn,nlo,s0,so2,q0z0,q2z0,q4z1,q5z2x0,q6z1,q7z0]
        .linarith only[hf,hp,dt,d0,ii,bn,en,rn,cn,nlo,c1,s0,so2,q0z0,q2z0,q5z2x0,q7z1]
      .linarith only[hf,hp,dt,d0,ii,bn,en,cn,a0,b1,s0,dlow,so2,q0z0,q1z1x0,q2z0,q4z1,q5z3x0]
   .rcases ugX Lq (1) with q3z0|q3z1
    .rcases ugX A (0) with q4z0|q4z1
     .rcases q1z1x2 with q6z0|⟨q6z1x0,q6z1x1,q6z1x2⟩
      .rcases ugX D (1) with q7z0|q7z1
       .rcases ugX N (0) with q8z0|q8z1
        .rcases ugX D (0) with q9z0|q9z1
         .rcases gl with q10z0|q10z1
          .rcases q1z1x3 with q11z0|q11z1
           .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,eqL,q0z0,q1z1x0,q4z0,q6z0,q10z0,q11z0]
           .linarith only[hf,hp,dt,ii,bn,en,rn,kn,so,cn,eqL,q0z0,q4z0,q6z0,q10z0,q11z1]
          .rcases gp with q11z0|⟨q11z1x0,q11z1x1,q11z1x2,q11z1x3⟩|⟨q11z2x0,q11z2x1,q11z2x2,q11z2x3⟩|⟨q11z3x0,q11z3x1,q11z3x2⟩
           .linarith only[hf,q10z1,q11z0]
           .linarith only[hf,hp,dt,ii,bn,en,so,cn,b1,dlow,q0z0,q1z1x0,q4z0,q6z0,q10z1,q11z1x0]
           .rcases q11z2x3 with q12z0|q12z1
            .linarith only[hf,hp,dt,bn,iv,en,so,cn,nlo,q0z0,q2z1,q4z0,q6z0,q9z0,q10z1,q11z2x0,q12z0]
            .linarith only[hf,hp,dt,bn,iv,en,so,cn,nlo,q0z0,q4z0,q6z0,q9z0,q10z1,q11z2x0,q12z1]
           .linarith only[hf,hp,dt,bn,iv,en,so,cn,eqL,b1,dlow,q0z0,q2z1,q3z0,q4z0,q6z0,q10z1,q11z3x0]
         .rcases gp with q10z0|⟨q10z1x0,q10z1x1,q10z1x2,q10z1x3⟩|⟨q10z2x0,q10z2x1,q10z2x2,q10z2x3⟩|⟨q10z3x0,q10z3x1,q10z3x2⟩
          .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,q0z0,q1z1x0,q4z0,q6z0,q9z1,q10z0]
          .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,q0z0,q1z1x0,q4z0,q6z0,q9z1,q10z1x0]
          .rcases q10z2x3 with q11z0|q11z1
           .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,q0z0,q1z1x0,q2z1,q4z0,q6z0,q8z0,q9z1,q11z0]
           .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,q0z0,q1z1x0,q4z0,q6z0,q8z0,q9z1,q11z1]
          .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,q0z0,q1z1x0,q2z1,q4z0,q6z0,q9z1,q10z3x0]
        .linarith only[hf,nlo,q7z0,q8z1]
       .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,c1,q0z0,q1z1x0,q4z0,q6z0,q7z1]
      .rcases ugX D (1) with q7z0|q7z1
       .rcases ugX N (0) with q8z0|q8z1
        .rcases ugX Lq (-1) with q9z0|q9z1
         .rcases gp with q10z0|⟨q10z1x0,q10z1x1,q10z1x2,q10z1x3⟩|⟨q10z2x0,q10z2x1,q10z2x2,q10z2x3⟩|⟨q10z3x0,q10z3x1,q10z3x2⟩
          .linarith only[hf,hp,dt,ii,bn,iv,en,kn,so,cn,eqL,b1,dlow,q0z0,q4z0,q9z0,q10z0]
          .rcases gl with q11z0|q11z1
           .linarith only[hf,hp,dt,ii,bn,iv,en,kn,so,cn,eqL,b1,dlow,q0z0,q4z0,q9z0,q11z0]
           .linarith only[hf,hp,dt,ii,iv,en,kn,cn,b1,dlow,q0z0,q4z0,q6z1x1,q10z1x0,q11z1]
          .linarith only[hf,eqL,q9z0,q10z2x0]
          .linarith only[hf,hp,dt,ii,bn,iv,en,so,cn,gn,eqL,b1,dlow,q0z0,q2z1,q4z0,q9z0,q10z3x0]
         .rcases ugX B (-1) with q10z0|q10z1
          .linarith only[hf,b1,q9z1,q10z0]
          .rcases gl with q11z0|q11z1
           .linarith only[hf,hp,dt,ii,iv,en,cn,eqL,dlow,q0z0,q4z0,q6z1x0,q6z1x1,q9z1,q10z1,q11z0]
           .rcases gp with q12z0|⟨q12z1x0,q12z1x1,q12z1x2,q12z1x3⟩|⟨q12z2x0,q12z2x1,q12z2x2,q12z2x3⟩|⟨q12z3x0,q12z3x1,q12z3x2⟩
            .linarith only[hf,q11z1,q12z0]
            .linarith only[hf,hp,dt,ii,iv,en,cn,eqL,dlow,q0z0,q4z0,q6z1x1,q9z1,q10z1,q11z1,q12z1x0]
            .rcases q12z2x3 with q13z0|q13z1
             .linarith only[hf,hp,dt,ii,iv,en,cn,eqL,q0z0,q2z1,q4z0,q6z1x1,q8z0,q9z1,q11z1,q12z2x1,q13z0]
             .linarith only[hf,hp,dt,ii,iv,en,cn,eqL,q0z0,q4z0,q6z1x1,q8z0,q9z1,q11z1,q12z2x1,q13z1]
            .linarith only[hf,hp,dt,ii,iv,en,cn,eqL,dlow,q0z0,q2z1,q4z0,q6z1x1,q9z1,q10z1,q11z1,q12z3x0]
        .linarith only[hf,nlo,q7z0,q8z1]
       .linarith only[hf,hp,dt,ii,bn,iv,en,so,cn,c1,q0z0,q4z0,q6z1x0,q6z1x1,q7z1]
     .linarith only[hf,a0,q2z1,q4z1]
    .linarith only[hf,hp,dt,ii,bn,iv,en,cn,a0,c1,eqL,b1,s0,dlow,so2,q0z0,q1z1x0,q2z1,q3z1]
 .rcases ugX B (-1) with q1z0|q1z1
  .linarith only[hf,eqL,b1,q0z1x1,q0z1x2,q0z1x3,q1z0]
  .linarith only[hf,hp,dt,bp,ii,en,rn,cn,eqL,dlow,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x5,q0z1x6,q1z1]
theorem pay77_131_1 {i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H)
 (m:Moving77 i b v k r e w a g ds):
  0<=513200406377687587941652037*i-835041973176773561224145610*v+272227257742983454238377050*k+145293728845403326373695755*r-315974163470322678320327769*e-196067140404435377519568273*w+37626839078064824578945899*(a-a%2)+59953511532943650400379748*c-56893478208306450648877338*g+455147825666451605191018704*D+1632017773139839867467952*H-382284398877998811484207424*ds+344508955031346716172678895*(if 0<g then e else 0):=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain ⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have nlo:2*N<=D:=by clear * - ii; dsimp only[N];omega
 have nhi:D<=2*N+1:=by clear * - ii; dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear * - ii; dsimp only[A];omega
 have a0:2*A<=a:=by clear * - ii; dsimp only[A];omega
 have a1:a<=2*A+1:=by clear * - ii; dsimp only[A];omega
 have eqG:g=16*G:=by clear * - gd;dsimp only[G];omega
 have eqC:c=32*C:=by clear * - hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear * - hc;clear * - hc;omega
 have c1:g<=c+16:=by clear * - hc;clear * - hc;omega
 have eqL:k-r+w=8*Lq:=by clear * - km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear * - ii; dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear * - ii; dsimp only[B];omega
 have er0:r-e=2*R:=by clear * - er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear * - ii; dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear * - ii; dsimp only[S];omega
 have dlow:2*B-Lq<=D:=by
  clear * - loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear * - pos an
  by_cases dp:0<ds
  .have ht:=(pos dp).2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear * - pos kn
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have so2:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear * - pos so
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have posV:ds=0\/v=0:=by
  clear * - pos d0
  by_cases dp:0<ds
  .exact Or.inr (pos dp).1
  .exact Or.inl (by omega)
 have posY:ds=0\/g=0\/e=i:=by
  clear * - pos gn d0
  by_cases dp:0<ds
  .by_cases gp:0<g
   .exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   .exact Or.inr (Or.inl (by omega))
  .exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear * - pos d0
  by_cases dp:0<ds
  .have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  .exact Or.inl (by omega)
 have src1:g=0\/i=0\/e=1:=by clear * - src ii iv vn gn;omega
 have av1:v=0\/a=1:=by clear * - av vn iv ii;omega
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear * - gn gd;clear * - gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear * - gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  .omega
  .omega
 have zlo:0<=Zh:=by clear * - en;dsimp only[Zh];split<;>omega
 have zhi:Zh<=e:=by clear * - en;dsimp only[Zh];split<;>omega
 have matchZ:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear * - gl;dsimp only[Zh];split<;>omega
 have zz:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear * - parts ii iv vn eqL gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  .refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   .obtain ⟨vr,vl,vn⟩:=three hv;omega
   .omega
  .omega
 have gp:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  .exact .inl gz
  .exact .inr (.inl ⟨q,by omega,t,u⟩)
  .dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  .exact .inr (.inr (.inr ⟨q,s,t⟩))
 have ax1:1 <= i \/ k<=13\/15<=k\/r<=10\/12<=r\/w<=20\/22<=w\/1<=a\/g<=15\/17<=g\/40<=H:=by clear * - ii an one;omega
 have ax2:1 <= i \/ k<=13\/15<=k\/r<=11\/13<=r\/w<=21\/23<=w\/a<=1\/3<=a\/g<=15\/17<=g\/30<=H:=by clear * - ii two;omega
 rw[eqA] at dt ⊢
 change 0<=513200406377687587941652037*i-835041973176773561224145610*v+272227257742983454238377050*k+145293728845403326373695755*r-315974163470322678320327769*e-196067140404435377519568273*w+37626839078064824578945899*(2*A)+59953511532943650400379748*c-56893478208306450648877338*g+455147825666451605191018704*D+1632017773139839867467952*H-382284398877998811484207424*ds+344508955031346716172678895*(Zh)
 by_contra! hn
 have hf:513200406377687587941652037*i-835041973176773561224145610*v+272227257742983454238377050*k+145293728845403326373695755*r-315974163470322678320327769*e-196067140404435377519568273*w+37626839078064824578945899*(2*A)+59953511532943650400379748*c-56893478208306450648877338*g+455147825666451605191018704*D+1632017773139839867467952*H-382284398877998811484207424*ds+344508955031346716172678895*(Zh)<= -1:=by clear * - hn;omega
 rcases gl with q0z0|q0z1
 .rcases zz with q1z0|⟨q1z1x0,q1z1x1,q1z1x2,q1z1x3⟩
  .linarith only[hf,q0z0,q1z0]
  .rcases av1 with q3z0|q3z1
   .rcases ugX Lq (0) with q4z0|q4z1
    .rcases ugX B (-1) with q5z0|q5z1
     .linarith only[hf,hp,dt,ii,bn,eu,kn,so,cn,eqL,b1,s0,dlow,det,zlo,q0z0,q3z0,q5z0]
     .rcases ugX R (-1) with q6z0|q6z1
      .linarith only[hf,eu,rn,er0,q6z0]
      .rcases ugX e (0) with q7z0|q7z1
       .linarith only[hf,hp,dt,ii,bn,rn,so,cn,eqL,s0,dlow,det,zlo,q0z0,q3z0,q4z0,q5z1,q7z0]
       .rcases ugX w (0) with q9z0|q9z1
        .rcases ugX S (0) with q10z0|q10z1
         .linarith only[hf,hp,dt,ii,cn,eqL,b0,er0,dlow,det,zlo,q0z0,q3z0,q5z1,q6z1,q7z1,q9z0,q10z0]
         .linarith only[hf,hp,dt,ii,eu,cn,eqL,s0,dlow,det,zlo,q0z0,q3z0,q4z0,q5z1,q9z0,q10z1]
        .rcases ugX i (0) with q10z0|q10z1
         .rcases ugX R (0) with q11z0|q11z1
          .linarith only[hf,bn,vn,eu,so,eqL,er0,q4z0,q9z1,q10z0,q11z0]
          .linarith only[hf,hp,dt,ii,bn,eu,so,cn,eqL,er0,s0,dlow,so2,zlo,q0z0,q3z0,q4z0,q5z1,q11z1]
         .rcases ugX k (-1) with q11z0|q11z1
          .linarith only[hf,bn,vn,iv,so,eqL,b0,er0,q5z1,q6z1,q7z1,q11z0]
          .linarith only[hf,hp,dt,bn,eu,cn,eqL,s0,dlow,det,so2,zlo,q0z0,q3z0,q4z0,q5z1,q10z1,q11z1]
    .linarith only[hf,hp,dt,ii,bn,eu,rn,cn,eqL,b1,s0,dlow,so2,zlo,q0z0,q1z1x0,q3z0,q4z1]
   .rcases ugX A (0) with q4z0|q4z1
    .rcases q1z1x2 with q5z0|⟨q5z1x0,q5z1x1,q5z1x2⟩
     .rcases ugX Lq (0) with q6z0|q6z1
      .rcases ugX B (-1) with q7z0|q7z1
       .linarith only[hf,hp,dt,ii,bn,eu,kn,cn,eqL,b1,s0,dlow,so2,zlo,q0z0,q4z0,q5z0,q7z0]
       .rcases ugX R (-1) with q8z0|q8z1
        .linarith only[hf,eu,rn,er0,q8z0]
        .rcases ugX e (0) with q9z0|q9z1
         .linarith only[hf,hp,dt,ii,bn,rn,so,cn,eqL,dlow,zlo,q0z0,q4z0,q5z0,q6z0,q7z1,q9z0]
         .rcases ugX R (0) with q10z0|q10z1
          .rcases ugX w (0) with q11z0|q11z1
           .linarith only[hf,hp,dt,ii,cn,eqL,b0,er0,dlow,zlo,q0z0,q4z0,q5z0,q7z1,q8z1,q9z1,q11z0]
           .rcases ugX i (0) with q12z0|q12z1
            .linarith only[hf,bn,vn,eu,so,eqL,er0,q6z0,q10z0,q11z1,q12z0]
            .rcases ugX w (1) with q13z0|q13z1
             .linarith only[hf,hp,dt,cn,eqL,b0,er0,dlow,zlo,q0z0,q4z0,q5z0,q7z1,q8z1,q9z1,q12z1,q13z0]
             .linarith only[hf,bn,vn,iv,eu,so,eqL,er0,q6z0,q10z0,q13z1]
          .linarith only[hf,hp,dt,ii,bn,eu,so,cn,eqL,er0,dlow,zlo,q0z0,q4z0,q5z0,q6z0,q7z1,q10z1]
      .linarith only[hf,hp,dt,ii,bn,eu,so,cn,eqL,b1,dlow,zlo,q0z0,q1z1x0,q4z0,q5z0,q6z1]
     .rcases ugX Lq (-1) with q7z0|q7z1
      .rcases q1z1x1 with q8z0|q8z1
       .linarith only[hf,hp,dt,bn,vn,iv,eu,so,cn,eqL,b1,dlow,zlo,q0z0,q4z0,q7z0,q8z0]
       .linarith only[hf,hp,dt,ii,bn,iv,eu,so,cn,a0,eqL,b1,dlow,zlo,q0z0,q3z1,q7z0,q8z1]
      .rcases ugX B (-1) with q8z0|q8z1
       .linarith only[hf,b1,q7z1,q8z0]
       .rcases ugX R (0) with q9z0|q9z1
        .linarith only[hf,eu,er0,q5z1x0,q9z0]
        .linarith only[hf,hp,dt,ii,iv,cn,eqL,er0,dlow,zlo,q0z0,q4z0,q5z1x0,q5z1x1,q7z1,q8z1,q9z1]
    .linarith only[hf,a0,q3z1,q4z1]
 .rcases matchZ with ⟨q1z0x0,q1z0x1⟩|⟨q1z1x0,q1z1x1⟩
  .linarith only[hf,q0z1,q1z0x0]
  .rcases posY with q2z0|q2z1|q2z2
   .rcases high with q3z0|⟨q3z1x0,q3z1x1,q3z1x2⟩
    .rcases ugX Lq (1) with q4z0|q4z1
     .rcases ugX R (8) with q5z0|q5z1
      .rcases ugX k (9) with q6z0|q6z1
       .rcases av1 with q7z0|q7z1
        .rcases gp with q8z0|⟨q8z1x0,q8z1x1,q8z1x2,q8z1x3⟩|⟨q8z2x0,q8z2x1,q8z2x2,q8z2x3⟩|⟨q8z3x0,q8z3x1,q8z3x2⟩
         .linarith only[hf,q0z1,q1z1x0,q8z0]
         .linarith only[hf,hp,dt,ii,bn,so,c1,b1,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q7z0,q8z1x0]
         .rcases q8z2x3 with q9z0|q9z1
          .linarith only[hf,hp,dt,bn,iv,so,an,nlo,c1,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q7z0,q8z2x0,q9z0]
          .rcases ugX N (0) with q10z0|q10z1
           .linarith only[hf,hp,dt,bn,iv,so,nlo,c1,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q7z0,q8z2x0,q9z1,q10z0]
           .linarith only[hf,hp,dt,ii,bn,rn,so,nlo,c1,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q7z0,q8z2x0,q10z1]
         .linarith only[hf,hp,dt,bn,so,an,c1,eqL,b1,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q4z0,q7z0,q8z3x0]
        .rcases ugX w (16) with q8z0|q8z1
         .rcases vz with q9z0|q9z1|q9z2
          .rcases gp with q10z0|⟨q10z1x0,q10z1x1,q10z1x2,q10z1x3⟩|⟨q10z2x0,q10z2x1,q10z2x2,q10z2x3⟩|⟨q10z3x0,q10z3x1,q10z3x2⟩
           .linarith only[hf,q0z1,q1z1x0,q10z0]
           .linarith only[hf,hp,dt,ii,bn,so,c1,b1,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q9z0,q10z1x0]
           .rcases q10z2x3 with q11z0|q11z1
            .linarith only[hf,hp,dt,bn,iv,so,nlo,c1,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q7z1,q9z0,q10z2x0,q11z0]
            .rcases ugX N (0) with q12z0|q12z1
             .linarith only[hf,hp,dt,bn,iv,so,nlo,c1,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q9z0,q10z2x0,q11z1,q12z0]
             .linarith only[hf,hp,dt,ii,bn,rn,so,nlo,c1,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q9z0,q10z2x0,q12z1]
           .linarith only[hf,hp,dt,ii,bn,so,c1,b1,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q7z1,q8z0,q9z0,q10z3x0]
          .linarith only[hf,q0z1,q1z1x0,q9z1]
          .rcases ugX v (0) with q10z0|q10z1
           .rcases gp with q11z0|⟨q11z1x0,q11z1x1,q11z1x2,q11z1x3⟩|⟨q11z2x0,q11z2x1,q11z2x2,q11z2x3⟩|⟨q11z3x0,q11z3x1,q11z3x2⟩
            .linarith only[hf,q0z1,q1z1x0,q11z0]
            .linarith only[hf,hp,dt,ii,bn,so,c1,b1,dlow,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q9z2,q10z0,q11z1x0]
            .rcases q11z2x3 with q12z0|q12z1
             .linarith only[hf,hp,dt,bn,iv,rn,so,nlo,c1,q0z1,q1z1x0,q1z1x1,q2z0,q7z1,q9z2,q10z0,q11z2x0,q12z0]
             .rcases ugX N (0) with q13z0|q13z1
              .linarith only[hf,hp,dt,bn,iv,so,nlo,c1,q0z1,q1z1x0,q1z1x1,q2z0,q9z2,q10z0,q11z2x0,q12z1,q13z0]
              .linarith only[hf,hp,dt,ii,bn,rn,so,nlo,c1,q0z1,q1z1x0,q1z1x1,q2z0,q9z2,q10z0,q11z2x0,q13z1]
            .linarith only[hf,hp,dt,ii,bn,so,c1,b1,dlow,q0z1,q1z1x0,q1z1x1,q2z0,q7z1,q8z0,q9z2,q10z0,q11z3x0]
           .rcases ugX R (7) with q11z0|q11z1
            .rcases gp with q12z0|⟨q12z1x0,q12z1x1,q12z1x2,q12z1x3⟩|⟨q12z2x0,q12z2x1,q12z2x2,q12z2x3⟩|⟨q12z3x0,q12z3x1,q12z3x2⟩
             .linarith only[hf,q0z1,q1z1x0,q12z0]
             .linarith only[hf,eu,er0,q0z1,q1z1x0,q11z0,q12z1x0]
             .rcases q12z2x3 with q13z0|q13z1
              .linarith only[hf,hp,dt,ii,bn,iv,rn,so,nlo,c1,q0z1,q1z1x0,q1z1x1,q2z0,q7z1,q9z2,q12z2x0,q13z0]
              .rcases q12z2x2 with q14z0|q14z1
               .linarith only[hf,q10z1,q14z0]
               .rcases ugX N (0) with q15z0|q15z1
                .linarith only[hf,hp,dt,ii,bn,iv,so,c1,q0z1,q1z1x0,q1z1x1,q2z0,q9z2,q12z2x0,q12z2x1,q13z1,q15z0]
                .linarith only[hf,hp,dt,ii,bn,iv,so,nlo,c1,q0z1,q1z1x0,q1z1x1,q2z0,q9z2,q12z2x0,q14z1,q15z1]
             .linarith only[hf,bn,iv,eu,so,er0,q0z1,q1z1x0,q5z0,q6z0,q7z1,q10z1,q12z3x0]
            .linarith only[hf,hp,dt,bn,iv,so,c1,b1,er0,dlow,q0z1,q1z1x0,q1z1x1,q2z0,q6z0,q9z2,q10z1,q11z1]
         .linarith only[hf,hp,dt,bn,vn,iv,so,c1,eqL,b1,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q4z0,q8z1]
       .linarith only[hf,hp,dt,ii,bn,iv,so,c1,eqL,b1,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q4z0,q6z1]
      .linarith only[hf,hp,dt,ii,bn,iv,so,c1,eqL,b1,er0,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q4z0,q5z1]
     .linarith only[hf,hp,dt,ii,bn,iv,so,c1,eqL,b1,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q4z1]
    .rcases ugX B (0) with q4z0|q4z1
     .rcases ugX k (9) with q6z0|q6z1
      .rcases ugX v (0) with q7z0|q7z1
       .rcases src1 with q8z0|q8z1|q8z2
        .linarith only[hf,q0z1,q1z1x0,q8z0]
        .linarith only[hf,hp,dt,bn,so,an,c1,eqL,b1,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z0,q7z0,q8z1]
        .linarith only[hf,hp,dt,bn,iv,so,an,c1,eqL,b1,dlow,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z0,q7z0,q8z2]
       .linarith only[hf,hp,dt,bn,iv,so,an,c1,b1,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q6z0,q7z1]
      .linarith only[hf,hp,dt,ii,bn,iv,so,c1,eqL,b1,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q4z0,q6z1]
     .rcases ugX Lq (2) with q5z0|q5z1
      .rcases ugX r (12) with q6z0|q6z1
       .linarith only[hf,bn,vn,iv,so,an,eqL,q0z1,q1z1x0,q3z1x0,q5z0,q6z0]
       .rcases ugX w (18) with q8z0|q8z1
        .linarith only[hf,hp,dt,ii,iv,an,c1,eqL,b0,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q8z0]
        .rcases vz with q9z0|q9z1|q9z2
         .rcases ugX k (10) with q10z0|q10z1
          .rcases ugX A (0) with q11z0|q11z1
           .rcases ugX R (6) with q12z0|q12z1
            .rcases ugX w (19) with q13z0|q13z1
             .linarith only[hf,hp,dt,ii,an,cn,eqL,b0,er0,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q6z1,q9z0,q12z0,q13z0]
             .rcases size with q14z0|q14z1
              .linarith only[hf,q0z1,q1z1x0,q14z0]
              .rcases q14z1 with q15z0|⟨q15z1x0,q15z1x1⟩
               .rcases ugX i (0) with q16z0|q16z1
                .linarith only[hf,bn,vn,eu,so,eqL,er0,q5z0,q12z0,q13z1,q16z0]
                .linarith only[hf,hp,a1,c1,eqL,b0,er0,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q6z1,q9z0,q11z0,q12z0,q15z0,q16z1]
               .linarith only[hf,bn,vn,iv,eu,so,an,er0,q3z1x0,q10z0,q12z0,q15z1x0]
            .rcases ugX G (1) with q13z0|q13z1
             .linarith only[hf,hp,ii,a1,eqG,c1,eqL,b0,er0,dlow,zlo,zhi,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q9z0,q11z0,q12z1,q13z0]
             .linarith only[hf,hp,dt,bn,vn,iv,so,an,eqG,c1,dlow,zlo,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q10z0,q13z1]
           .rcases src1 with q12z0|q12z1|q12z2
            .linarith only[hf,q0z1,q1z1x0,q12z0]
            .linarith only[hf,hp,bn,so,a0,c1,eqL,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q9z0,q11z1,q12z1]
            .linarith only[hf,hp,bn,iv,so,a0,c1,eqL,dlow,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q9z0,q11z1,q12z2]
          .linarith only[hf,hp,dt,ii,bn,so,c1,eqL,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q4z1,q5z0,q9z0,q10z1]
         .linarith only[hf,q0z1,q1z1x0,q9z1]
         .rcases ugX v (0) with q10z0|q10z1
          .rcases ugX A (0) with q11z0|q11z1
           .rcases ugX w (19) with q13z0|q13z1
            .linarith only[hf,hp,dt,ii,an,cn,eqL,b0,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q6z1,q9z2,q10z0,q13z0]
            .rcases size with q14z0|q14z1
             .linarith only[hf,q0z1,q1z1x0,q14z0]
             .rcases q14z1 with q15z0|⟨q15z1x0,q15z1x1⟩
              .rcases ugX i (0) with q16z0|q16z1
               .linarith only[hf,bn,vn,so,a1,eqL,q3z1x0,q5z0,q11z0,q13z1,q15z0,q16z0]
               .linarith only[hf,hp,a1,c1,eqL,b0,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q6z1,q9z2,q10z0,q11z0,q15z0,q16z1]
              .linarith only[hf,hp,dt,bn,so,an,c1,eqL,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q6z1,q9z2,q10z0,q15z1x0]
           .linarith only[hf,hp,bn,iv,so,cn,a0,eqL,dlow,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q9z2,q10z0,q11z1]
          .rcases av1 with q11z0|q11z1
           .linarith only[hf,q10z1,q11z0]
           .rcases ugX G (1) with q12z0|q12z1
            .linarith only[hf,bn,iv,so,eqG,eqL,q3z1x0,q5z0,q8z1,q10z1,q11z1,q12z0]
            .linarith only[hf,hp,dt,ii,bn,iv,so,eqG,c1,eqL,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q9z2,q11z1,q12z1]
      .rcases ugX G (2) with q7z0|q7z1
       .rcases ugX Lq (5) with q8z0|q8z1
        .rcases ugX C (0) with q9z0|q9z1
         .rcases ugX R (5) with q10z0|q10z1
          .rcases ugX e (0) with q11z0|q11z1
           .linarith only[hf,vn,iv,an,er0,q0z1,q1z1x0,q3z1x0,q3z1x1,q10z0,q11z0]
           .rcases ugX R (4) with q12z0|q12z1
            .linarith only[hf,vn,iv,eu,an,er0,q0z1,q1z1x0,q3z1x0,q3z1x1,q12z0]
            .rcases ugX B (1) with q13z0|q13z1
             .rcases ugX v (0) with q14z0|q14z1
              .rcases ugX D (-1) with q15z0|q15z1
               .rcases ugX w (21) with q18z0|q18z1
                .rcases ax1 with q19z0|q19z1|q19z2|q19z3|q19z4|q19z5|q19z6|q19z7|q19z8|q19z9|q19z10
                 .linarith only[hf,hp,dt,an,cn,eqL,er0,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q11z1,q12z1,q14z0,q15z0,q18z0,q19z0]
                 .linarith only[hf,eqL,er0,dlow,q4z1,q11z1,q12z1,q15z0,q18z0,q19z1]
                 .linarith only[hf,eu,an,eqL,b1,er0,q0z1,q1z1x0,q3z1x0,q10z0,q13z0,q19z2]
                 .linarith only[hf,er0,q11z1,q12z1,q19z3]
                 .linarith only[hf,eu,er0,q10z0,q19z4]
                 .linarith only[hf,eu,an,er0,q0z1,q1z1x0,q3z1x0,q10z0,q19z5]
                 .linarith only[hf,q18z0,q19z6]
                 .linarith only[hf,eu,er0,q0z1,q1z1x0,q3z1x0,q10z0,q18z0,q19z7]
                 .linarith only[hf,q0z1,q1z1x0,q19z8]
                 .linarith only[hf,eu,an,er0,q3z1x0,q10z0,q18z0,q19z9]
                 .linarith only[hf,dt,ii,an,cn,eqL,er0,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q11z1,q12z1,q14z0,q15z0,q18z0,q19z10]
                .rcases ugX i (0) with q19z0|q19z1
                 .linarith only[hf,eu,eqC,c1,er0,q3z1x2,q9z0,q10z0,q18z1,q19z0]
                 .rcases ugX A (0) with q20z0|q20z1
                  .linarith only[hf,hp,a1,eqC,c1,eqL,er0,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q9z0,q11z1,q12z1,q14z0,q15z0,q19z1,q20z0]
                  .linarith only[hf,vn,iv,eu,a0,er0,q0z1,q1z1x0,q3z1x0,q3z1x2,q10z0,q20z1]
               .linarith only[hf,hp,dt,ii,eqC,c1,eqL,er0,q1z1x1,q2z0,q3z1x2,q5z1,q9z0,q11z1,q12z1,q14z0,q15z1]
              .linarith only[hf,iv,eu,an,er0,q0z1,q1z1x0,q3z1x0,q3z1x1,q10z0,q14z1]
             .linarith only[hf,hp,dt,ii,vn,eu,c1,eqL,b0,er0,dlow,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x1,q10z0,q13z1]
          .rcases ugX B (1) with q11z0|q11z1
           .rcases vz with q13z0|q13z1|q13z2
            .rcases ugX k (14) with q14z0|q14z1
             .rcases ugX A (0) with q15z0|q15z1
              .linarith only[hf,a1,eqC,c1,eqL,er0,zlo,zhi,q3z1x0,q5z1,q9z0,q10z1,q14z0,q15z0]
              .rcases ugX D (-1) with q16z0|q16z1
               .rcases ugX w (22) with q19z0|q19z1
                .rcases ax2 with q20z0|q20z1|q20z2|q20z3|q20z4|q20z5|q20z6|q20z7|q20z8|q20z9|q20z10|q20z11
                 .linarith only[hf,hp,cn,a0,eqL,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q13z0,q15z1,q16z0,q19z0,q20z0]
                 .linarith only[hf,a0,eqL,dlow,q0z1,q1z1x0,q3z1x0,q4z1,q15z1,q16z0,q19z0,q20z1]
                 .linarith only[hf,q14z0,q20z2]
                 .linarith only[hf,a0,q0z1,q1z1x0,q3z1x0,q15z1,q19z0,q20z3]
                 .linarith only[hf,eqL,dlow,q4z1,q14z0,q16z0,q19z0,q20z4]
                 .linarith only[hf,a0,eqL,q0z1,q1z1x0,q3z1x0,q5z1,q14z0,q15z1,q20z5]
                 .linarith only[hf,q19z0,q20z6]
                 .linarith only[hf,a0,q15z1,q20z7]
                 .linarith only[hf,eqL,q0z1,q1z1x0,q3z1x0,q5z1,q14z0,q19z0,q20z8]
                 .linarith only[hf,q0z1,q1z1x0,q20z9]
                 .linarith only[hf,a0,eqL,q3z1x0,q5z1,q14z0,q15z1,q19z0,q20z10]
                 .linarith only[hf,ii,cn,a0,eqL,dlow,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q5z1,q13z0,q15z1,q19z0,q20z11]
                .rcases ugX A (1) with q20z0|q20z1
                 .rcases src1 with q21z0|q21z1|q21z2
                  .linarith only[hf,q0z1,q1z1x0,q21z0]
                  .linarith only[hf,a1,eqC,c1,zlo,zhi,q3z1x0,q3z1x2,q9z0,q19z1,q20z0,q21z1]
                  .linarith only[hf,a1,eqC,c1,er0,q3z1x0,q9z0,q10z1,q19z1,q20z0,q21z2]
                 .rcases ugX R (6) with q21z0|q21z1
                  .rcases ugX w (23) with q22z0|q22z1
                   .linarith only[hf,hp,ii,a0,c1,eqL,er0,dlow,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q13z0,q16z0,q20z1,q21z0,q22z0]
                   .rcases ugX i (0) with q23z0|q23z1
                    .linarith only[hf,eu,eqC,c1,er0,q3z1x2,q9z0,q21z0,q22z1,q23z0]
                    .rcases ugX k (12) with q24z0|q24z1
                     .linarith only[hf,vn,iv,eqC,c1,eqL,er0,dlow,q3z1x2,q4z1,q9z0,q16z0,q21z0,q22z1,q24z0]
                     .linarith only[hf,hp,eu,c1,eqL,b1,er0,dlow,q0z1,q1z1x0,q1z1x1,q2z0,q11z0,q13z0,q20z1,q21z0,q23z1,q24z1]
                  .rcases ugX e (0) with q22z0|q22z1
                   .rcases ugX A (2) with q23z0|q23z1
                    .linarith only[hf,a1,eqC,c1,eqL,er0,dlow,zlo,zhi,q3z1x0,q4z1,q9z0,q14z0,q16z0,q21z1,q23z0]
                    .rcases ugX R (7) with q24z0|q24z1
                     .rcases ugX w (24) with q25z0|q25z1
                      .linarith only[hf,hp,ii,en,c1,eqL,er0,dlow,q0z1,q1z1x0,q1z1x1,q2z0,q4z1,q13z0,q16z0,q21z1,q23z1,q25z0]
                      .rcases src1 with q26z0|q26z1|q26z2
                       .linarith only[hf,q0z1,q1z1x0,q26z0]
                       .linarith only[hf,eqC,c1,er0,q3z1x2,q9z0,q22z0,q24z0,q25z1,q26z1]
                       .linarith only[hf,q22z0,q26z2]
                     .linarith only[hf,hp,ii,en,a1,eqC,c1,eqL,er0,dlow,q1z1x1,q2z0,q3z1x0,q3z1x2,q4z1,q9z0,q13z0,q16z0,q24z1]
                   .linarith only[hf,hp,eqC,c1,eqL,er0,dlow,q1z1x1,q2z0,q3z1x2,q4z1,q9z0,q13z0,q14z0,q16z0,q20z1,q21z1,q22z1]
               .linarith only[hf,hp,ii,a0,eqC,c1,eqL,zlo,q1z1x1,q2z0,q3z1x0,q3z1x2,q5z1,q9z0,q13z0,q15z1,q16z1]
             .linarith only[hf,hp,ii,rn,a1,eqC,c1,eqL,b1,dlow,zlo,q1z1x1,q2z0,q3z1x0,q9z0,q11z0,q13z0,q14z1]
            .linarith only[hf,q0z1,q1z1x0,q13z1]
            .rcases av1 with q14z0|q14z1
             .rcases ugX A (1) with q15z0|q15z1
              .linarith only[hf,hp,ii,a1,eqC,c1,eqL,er0,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q5z1,q9z0,q10z1,q13z2,q14z0,q15z0]
              .rcases ugX R (6) with q16z0|q16z1
               .rcases ugX w (23) with q17z0|q17z1
                .linarith only[hf,hp,ii,cn,a0,eqL,er0,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q5z1,q10z1,q13z2,q14z0,q15z1,q17z0]
                .rcases ugX i (0) with q18z0|q18z1
                 .linarith only[hf,eu,eqC,c1,er0,q3z1x2,q9z0,q16z0,q17z1,q18z0]
                 .rcases ugX A (2) with q19z0|q19z1
                  .linarith only[hf,hp,a1,eqC,c1,eqL,er0,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q5z1,q9z0,q10z1,q13z2,q14z0,q18z1,q19z0]
                  .linarith only[hf,hp,a0,eqC,c1,eqL,er0,dlow,q1z1x1,q2z0,q3z1x0,q3z1x2,q4z1,q5z1,q9z0,q13z2,q14z0,q16z0,q19z1]
               .linarith only[hf,hp,ii,a1,eqC,c1,eqL,er0,dlow,q1z1x1,q2z0,q3z1x0,q3z1x2,q4z1,q5z1,q9z0,q13z2,q14z0,q16z1]
             .linarith only[hf,hp,dt,ii,iv,eqC,c1,eqL,er0,dlow,q1z1x1,q2z0,q3z1x0,q4z1,q5z1,q9z0,q10z1,q13z2,q14z1]
           .linarith only[hf,hp,ii,bn,vn,so,a1,eqC,c1,eqL,b0,dlow,zlo,q1z1x1,q2z0,q3z1x0,q3z1x1,q9z0,q11z1]
         .linarith only[hf,hp,dt,ii,bn,iv,so,an,eqC,c0,eqL,b1,dlow,zlo,q1z1x1,q2z0,q3z1x0,q8z0,q9z1]
        .linarith only[hf,hp,ii,iv,a1,eqG,c1,eqL,b1,dlow,zlo,q1z1x1,q2z0,q3z1x0,q3z1x1,q3z1x2,q7z0,q8z1]
       .rcases ugX B (3) with q8z0|q8z1
        .linarith only[hf,hp,dt,ii,bn,iv,so,an,eqG,c1,eqL,b1,dlow,zlo,q1z1x1,q2z0,q3z1x0,q7z1,q8z0]
        .rcases ugX Lq (8) with q9z0|q9z1
         .linarith only[hf,hp,dt,ii,bn,so,eqG,c1,eqL,dlow,zlo,q1z1x1,q2z0,q3z1x1,q7z1,q8z1,q9z0]
         .rcases ugX C (1) with q10z0|q10z1
          .linarith only[hf,hp,ii,bn,vn,so,a1,eqC,c1,eqL,b1,dlow,zlo,q1z1x1,q2z0,q3z1x0,q3z1x1,q9z1,q10z0]
          .linarith only[hf,hp,dt,ii,bn,iv,so,an,eqC,c1,b1,dlow,zlo,q1z1x1,q2z0,q3z1x0,q3z1x1,q10z1]
   .linarith only[hf,q0z1,q1z1x0,q2z1]
   .rcases vz with q3z0|q3z1|q3z2
    .rcases high with q4z0|⟨q4z1x0,q4z1x1,q4z1x2⟩
     .rcases gp with q5z0|⟨q5z1x0,q5z1x1,q5z1x2,q5z1x3⟩|⟨q5z2x0,q5z2x1,q5z2x2,q5z2x3⟩|⟨q5z3x0,q5z3x1,q5z3x2⟩
      .linarith only[hf,q0z1,q1z1x0,q5z0]
      .linarith only[hf,hp,dt,d0,bn,cn,b1,s0,dlow,so2,zlo,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z0,q5z1x0]
      .rcases q5z2x3 with q6z0|q6z1
       .linarith only[hf,hp,dt,d0,bn,cn,nlo,a0,s0,so2,zlo,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z0,q5z2x0,q6z0]
       .rcases ugX N (0) with q7z0|q7z1
        .linarith only[hf,hp,dt,d0,bn,eu,cn,nlo,s0,so2,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q5z2x0,q6z1,q7z0]
        .linarith only[hf,hp,dt,d0,bn,rn,cn,nlo,c1,s0,so2,zlo,q1z1x1,q2z2,q3z0,q5z2x0,q7z1]
      .linarith only[hf,hp,dt,d0,bn,cn,a0,b1,s0,dlow,so2,zlo,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z0,q5z3x0]
     .rcases ugX Lq (1) with q5z0|q5z1
      .linarith only[hf,hp,dt,d0,bn,an,cn,eqL,b1,s0,dlow,so2,zlo,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z1x0,q5z0]
      .rcases ugX B (0) with q6z0|q6z1
       .linarith only[hf,b1,q5z1,q6z0]
       .rcases ugX r (10) with q7z0|q7z1
        .linarith only[hf,vn,eu,an,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x1,q7z0]
        .rcases size with q8z0|q8z1
         .linarith only[hf,q0z1,q1z1x0,q8z0]
         .rcases q8z1 with q9z0|⟨q9z1x0,q9z1x1⟩
          .rcases ugX Lq (2) with q10z0|q10z1
           .rcases ugX r (12) with q11z0|q11z1
            .linarith only[hf,bn,vn,eu,so,an,eqL,q0z1,q1z1x0,q2z2,q4z1x0,q10z0,q11z0]
            .rcases ugX R (6) with q13z0|q13z1
             .rcases ugX A (0) with q14z0|q14z1
              .linarith only[hf,hp,dt,a1,c1,eqL,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q5z1,q6z1,q9z0,q10z0,q11z1,q13z0,q14z0]
              .linarith only[hf,bn,vn,eu,so,a0,eqL,er0,q0z1,q1z1x0,q2z2,q4z1x0,q10z0,q13z0,q14z1]
             .rcases ugX A (0) with q14z0|q14z1
              .linarith only[hf,hp,dt,a1,c1,eqL,er0,dlow,zlo,zhi,q2z2,q3z0,q4z1x0,q5z1,q6z1,q9z0,q10z0,q13z1,q14z0]
              .linarith only[hf,hp,bn,so,c1,eqL,er0,s0,dlow,so2,zlo,zhi,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q10z0,q13z1,q14z1]
           .rcases sh with q11z0|q11z1|q11z2|q11z3
            .rcases ugX Lq (3) with q12z0|q12z1
             .rcases ugX A (0) with q13z0|q13z1
              .rcases ugX R (5) with q14z0|q14z1
               .linarith only[hf,hp,a1,c1,eqL,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q7z1,q9z0,q10z1,q11z0,q13z0,q14z0]
               .linarith only[hf,hp,a1,c1,eqL,er0,dlow,zlo,zhi,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q11z0,q13z0,q14z1]
              .rcases ugX R (5) with q15z0|q15z1
               .linarith only[hf,eu,a0,er0,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x2,q13z1,q15z0]
               .rcases ugX H (29) with q16z0|q16z1
                .rcases ugX R (6) with q17z0|q17z1
                 .rcases ugX A (2) with q18z0|q18z1
                  .rcases src1 with q19z0|q19z1|q19z2
                   .linarith only[hf,q0z1,q1z1x0,q19z0]
                   .rcases ax2 with q20z0|q20z1|q20z2|q20z3|q20z4|q20z5|q20z6|q20z7|q20z8|q20z9|q20z10|q20z11
                    .linarith only[hf,q19z1,q20z0]
                    .linarith only[hf,eqL,er0,q2z2,q4z1x2,q9z0,q10z1,q15z1,q19z1,q20z1]
                    .linarith only[hf,hp,ii,c1,eqL,er0,dlow,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q11z0,q12z0,q13z1,q17z0,q20z2]
                    .linarith only[hf,er0,zlo,zhi,q15z1,q20z3]
                    .linarith only[hf,er0,q2z2,q17z0,q19z1,q20z4]
                    .linarith only[hf,hp,ii,c1,eqL,er0,dlow,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q10z1,q11z0,q13z1,q15z1,q20z5]
                    .linarith only[hf,er0,q2z2,q4z1x2,q9z0,q17z0,q19z1,q20z6]
                    .linarith only[hf,hp,ii,c1,eqL,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q11z0,q13z1,q15z1,q20z7]
                    .linarith only[hf,er0,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x2,q17z0,q19z1,q20z8]
                    .linarith only[hf,q0z1,q1z1x0,q20z9]
                    .linarith only[hf,q9z0,q20z10]
                    .linarith only[hf,q16z0,q20z11]
                   .linarith only[hf,hp,a1,c1,eqL,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q11z0,q15z1,q18z0,q19z2]
                  .linarith only[hf,eu,a0,er0,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x2,q17z0,q18z1]
                 .rcases src1 with q18z0|q18z1|q18z2
                  .linarith only[hf,q0z1,q1z1x0,q18z0]
                  .rcases ugX A (2) with q19z0|q19z1
                   .linarith only[hf,hp,ii,a1,c1,eqL,er0,dlow,zlo,zhi,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q11z0,q17z1,q19z0]
                   .rcases ugX R (7) with q20z0|q20z1
                    .rcases ugX w (24) with q21z0|q21z1
                     .linarith only[hf,hp,ii,c1,eqL,er0,dlow,zlo,zhi,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q10z1,q11z0,q17z1,q19z1,q21z0]
                     .linarith only[hf,er0,q2z2,q4z1x2,q9z0,q18z1,q20z0,q21z1]
                    .linarith only[hf,hp,ii,a1,c1,eqL,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q6z1,q9z0,q10z1,q11z0,q20z1]
                  .linarith only[hf,hp,a1,c1,eqL,er0,dlow,zlo,zhi,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q6z1,q9z0,q10z1,q11z0,q17z1,q18z2]
                .rcases src1 with q17z0|q17z1|q17z2
                 .linarith only[hf,q0z1,q1z1x0,q17z0]
                 .rcases ugX A (4) with q18z0|q18z1
                  .rcases ugX R (7) with q19z0|q19z1
                   .rcases ugX A (2) with q20z0|q20z1
                    .rcases ugX R (6) with q21z0|q21z1
                     .rcases ugX w (22) with q22z0|q22z1
                      .linarith only[hf,ii,c1,eqL,er0,dlow,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q10z1,q11z0,q13z1,q15z1,q16z1,q22z0]
                      .linarith only[hf,er0,q2z2,q4z1x2,q9z0,q17z1,q21z0,q22z1]
                     .linarith only[hf,ii,a1,c1,eqL,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q11z0,q16z1,q20z0,q21z1]
                    .rcases ugX w (24) with q21z0|q21z1
                     .linarith only[hf,ii,a0,c1,eqL,dlow,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q10z1,q11z0,q16z1,q20z1,q21z0]
                     .linarith only[hf,er0,q2z2,q4z1x2,q9z0,q17z1,q19z0,q21z1]
                   .linarith only[hf,ii,a1,c1,eqL,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q11z0,q16z1,q18z0,q19z1]
                  .linarith only[hf,ii,a0,c1,eqL,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q6z1,q9z0,q10z1,q11z0,q16z1,q18z1]
                 .linarith only[hf,a1,c1,eqL,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q6z1,q9z0,q10z1,q11z0,q15z1,q16z1,q17z2]
             .linarith only[hf,hp,a1,c1,eqL,b1,dlow,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x1,q4z1x2,q9z0,q11z0,q12z1]
            .linarith only[hf,hp,dt,a1,c1,eqL,b1,s0,dlow,det,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q11z1]
            .linarith only[hf,hp,d0,bn,a1,c1,b1,s0,dlow,so2,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x1,q7z1,q11z2]
            .rcases ugX S (0) with q13z0|q13z1
             .rcases ugX R (6) with q15z0|q15z1
              .rcases ugX ds (0) with q16z0|q16z1
               .rcases ugX Lq (3) with q17z0|q17z1
                .rcases src1 with q20z0|q20z1|q20z2
                 .linarith only[hf,q0z1,q1z1x0,q20z0]
                 .rcases ugX A (1) with q21z0|q21z1
                  .rcases ugX w (22) with q22z0|q22z1
                   .rcases ugX A (0) with q23z0|q23z1
                    .rcases ugX R (5) with q24z0|q24z1
                     .linarith only[hf,er0,q2z2,q7z1,q20z1,q24z0]
                     .linarith only[hf,hp,ii,a1,c1,eqL,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q16z0,q23z0,q24z1]
                    .rcases ax2 with q24z0|q24z1|q24z2|q24z3|q24z4|q24z5|q24z6|q24z7|q24z8|q24z9|q24z10|q24z11
                     .linarith only[hf,q20z1,q24z0]
                     .linarith only[hf,a0,eqL,q0z1,q1z1x0,q4z1x0,q10z1,q22z0,q23z1,q24z1]
                     .linarith only[hf,hp,ii,c1,eqL,dlow,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q16z0,q17z0,q22z0,q23z1,q24z2]
                     .linarith only[hf,a0,q0z1,q1z1x0,q4z1x0,q22z0,q23z1,q24z3]
                     .linarith only[hf,hp,ii,c1,eqL,dlow,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q10z1,q16z0,q22z0,q23z1,q24z4]
                     .linarith only[hf,hp,ii,c1,eqL,dlow,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q7z1,q10z1,q16z0,q23z1,q24z5]
                     .linarith only[hf,q22z0,q24z6]
                     .linarith only[hf,a0,q23z1,q24z7]
                     .linarith only[hf,hp,ii,c1,eqL,dlow,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q10z1,q16z0,q22z0,q23z1,q24z8]
                     .linarith only[hf,q0z1,q1z1x0,q24z9]
                     .linarith only[hf,q9z0,q24z10]
                     .linarith only[hf,ii,a0,c1,eqL,dlow,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q10z1,q16z0,q22z0,q23z1,q24z11]
                   .linarith only[hf,a1,q2z2,q4z1x0,q4z1x2,q9z0,q20z1,q21z0,q22z1]
                  .linarith only[hf,a0,er0,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x2,q15z0,q20z1,q21z1]
                 .rcases ugX k (12) with q21z0|q21z1
                  .linarith only[hf,eu,eqL,q2z2,q4z1x2,q7z1,q9z0,q10z1,q21z0]
                  .linarith only[hf,hp,a1,c1,eqL,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q7z1,q9z0,q16z0,q17z0,q20z2,q21z1]
                .linarith only[hf,hp,vn,eu,a1,c1,eqL,b1,er0,dlow,q1z1x1,q2z2,q4z1x0,q4z1x1,q9z0,q15z0,q16z0,q17z1]
               .linarith only[hf,dt,eu,a0,er0,q0z1,q1z1x0,q2z2,q4z1x0,q11z3,q13z0,q15z0,q16z1]
              .rcases src1 with q16z0|q16z1|q16z2
               .linarith only[hf,q0z1,q1z1x0,q16z0]
               .rcases ugX A (5) with q17z0|q17z1
                .rcases ugX R (8) with q18z0|q18z1
                 .rcases ugX ds (0) with q19z0|q19z1
                  .rcases ugX A (4) with q20z0|q20z1
                   .rcases ugX A (2) with q22z0|q22z1
                    .linarith only[hf,hp,ii,a1,c1,eqL,b1,er0,dlow,zlo,zhi,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q15z1,q19z0,q22z0]
                    .rcases ugX R (7) with q23z0|q23z1
                     .rcases ugX w (24) with q24z0|q24z1
                      .linarith only[hf,hp,ii,c1,eqL,b1,er0,dlow,zlo,zhi,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q10z1,q15z1,q19z0,q22z1,q24z0]
                      .linarith only[hf,er0,q2z2,q4z1x2,q9z0,q16z1,q23z0,q24z1]
                     .linarith only[hf,hp,ii,a1,c1,eqL,b1,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q19z0,q20z0,q23z1]
                   .linarith only[hf,hp,ii,a0,c1,eqL,b1,dlow,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q9z0,q10z1,q16z1,q19z0,q20z1]
                  .linarith only[hf,hp,a1,c1,eqL,b1,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q11z3,q13z0,q16z1,q18z0,q19z1]
                 .linarith only[hf,hp,dt,ii,a1,c1,eqL,b1,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q17z0,q18z1]
                .linarith only[hf,hp,ii,bn,a0,c1,eqL,b1,dlow,so2,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q9z0,q10z1,q13z0,q17z1]
               .rcases ugX ds (0) with q17z0|q17z1
                .linarith only[hf,hp,a1,c1,eqL,b1,er0,dlow,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q9z0,q10z1,q15z1,q16z2,q17z0]
                .linarith only[hf,hp,bn,a1,c1,eqL,b1,dlow,so2,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q11z3,q13z0,q16z2,q17z1]
             .linarith only[hf,hp,bn,a1,c1,eqL,b1,s0,dlow,so2,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q11z3,q13z1]
          .rcases ugX A (2) with q10z0|q10z1
           .rcases ugX C (0) with q11z0|q11z1
            .linarith only[hf,eqC,q9z1x0,q9z1x1,q11z0]
            .rcases ugX S (0) with q12z0|q12z1
             .rcases ugX ds (0) with q13z0|q13z1
              .rcases ugX C (1) with q14z0|q14z1
               .rcases ugX Lq (8) with q15z0|q15z1
                .rcases ugX B (3) with q16z0|q16z1
                 .rcases ugX G (2) with q17z0|q17z1
                  .linarith only[hf,hp,dt,bn,so,an,eqG,eqC,b1,dlow,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x1,q11z1,q13z0,q17z0]
                  .linarith only[hf,hp,dt,bn,so,an,eqG,eqC,eqL,b1,dlow,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q11z1,q13z0,q16z0,q17z1]
                 .linarith only[hf,hp,dt,bn,so,an,eqC,eqL,dlow,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x1,q11z1,q13z0,q15z0,q16z1]
                .linarith only[hf,hp,vn,a1,eqC,c1,eqL,b1,dlow,zlo,q1z1x1,q2z2,q4z1x0,q4z1x1,q10z0,q13z0,q14z0,q15z1]
               .linarith only[hf,hp,dt,bn,so,an,eqC,c1,b1,dlow,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x1,q13z0,q14z1]
              .linarith only[hf,hp,dt,bn,eqC,c1,b1,dlow,af,so2,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q11z1,q12z0,q13z1]
             .linarith only[hf,dt,s0,q10z0,q12z1]
           .linarith only[hf,hp,d0,bn,a0,b1,s0,dlow,so2,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q9z1x1,q10z1]
    .linarith only[hf,q0z1,q1z1x0,q3z1]
    .rcases high with q4z0|⟨q4z1x0,q4z1x1,q4z1x2⟩
     .rcases gp with q5z0|⟨q5z1x0,q5z1x1,q5z1x2,q5z1x3⟩|⟨q5z2x0,q5z2x1,q5z2x2,q5z2x3⟩|⟨q5z3x0,q5z3x1,q5z3x2⟩
      .linarith only[hf,q0z1,q1z1x0,q5z0]
      .linarith only[hf,hp,dt,bn,iv,so,cn,b1,s0,dlow,so2,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q4z0,q5z1x0]
      .rcases q5z2x3 with q6z0|q6z1
       .linarith only[hf,hp,dt,d0,bn,iv,rn,cn,nlo,a0,s0,so2,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q5z2x0,q6z0]
       .rcases ugX N (0) with q7z0|q7z1
        .linarith only[hf,hp,dt,d0,bn,iv,cn,nlo,s0,so2,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q5z2x0,q6z1,q7z0]
        .linarith only[hf,hp,dt,d0,bn,iv,rn,cn,nlo,c1,s0,so2,q1z1x1,q2z2,q3z2,q5z2x0,q7z1]
      .linarith only[hf,hp,dt,d0,bn,iv,cn,a0,b1,s0,dlow,so2,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q4z0,q5z3x0]
     .rcases ugX Lq (1) with q5z0|q5z1
      .linarith only[hf,hp,dt,d0,bn,iv,a0,c1,eqL,b1,s0,dlow,so2,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q4z1x0,q5z0]
      .rcases ugX B (0) with q6z0|q6z1
       .linarith only[hf,b1,q5z1,q6z0]
       .rcases ugX R (4) with q7z0|q7z1
        .linarith only[hf,dt,d0,vn,eu,a0,er0,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x1,q7z0]
        .rcases size with q8z0|q8z1
         .linarith only[hf,q0z1,q1z1x0,q8z0]
         .rcases ugX Lq (2) with q10z0|q10z1
          .rcases ugX R (5) with q11z0|q11z1
           .linarith only[hf,d0,bn,vn,eu,an,eqL,er0,s0,so2,q0z1,q1z1x0,q2z2,q4z1x0,q10z0,q11z0]
           .rcases ugX A (0) with q12z0|q12z1
            .rcases q8z1 with q13z0|⟨q13z1x0,q13z1x1⟩
             .linarith only[hf,hp,dt,iv,a1,c1,eqL,er0,dlow,q1z1x1,q2z2,q3z2,q4z1x0,q5z1,q6z1,q10z0,q11z1,q12z0,q13z0]
             .linarith only[hf,hp,dt,bn,iv,so,an,c1,eqL,dlow,q1z1x1,q2z2,q3z2,q4z1x0,q6z1,q10z0,q12z0,q13z1x0]
            .linarith only[hf,hp,d0,bn,iv,a0,c1,eqL,s0,dlow,so2,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q4z1x0,q6z1,q10z0,q12z1]
          .rcases sh with q11z0|q11z1|q11z2|q11z3
           .rcases q8z1 with q12z0|⟨q12z1x0,q12z1x1⟩
            .rcases ugX A (0) with q13z0|q13z1
             .linarith only[hf,hp,iv,cn,a1,eqL,er0,dlow,q1z1x1,q2z2,q3z2,q4z1x0,q6z1,q7z1,q10z1,q11z0,q12z0,q13z0]
             .rcases ugX R (5) with q14z0|q14z1
              .linarith only[hf,eu,a0,er0,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x2,q13z1,q14z0]
              .rcases ugX A (2) with q15z0|q15z1
               .linarith only[hf,hp,iv,cn,a1,eqL,b1,er0,dlow,q1z1x1,q2z2,q3z2,q4z1x0,q10z1,q11z0,q12z0,q14z1,q15z0]
               .linarith only[hf,hp,iv,cn,a0,eqL,b1,dlow,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x2,q10z1,q11z0,q12z0,q15z1]
            .rcases ugX C (0) with q14z0|q14z1
             .linarith only[hf,eqC,q12z1x0,q12z1x1,q14z0]
             .rcases ugX G (2) with q15z0|q15z1
              .linarith only[hf,hp,dt,bn,iv,so,an,eqG,eqC,b1,dlow,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q11z0,q14z1,q15z0]
              .rcases ugX Lq (7) with q16z0|q16z1
               .linarith only[hf,hp,dt,bn,iv,so,an,eqG,c1,eqL,b1,dlow,q1z1x1,q2z2,q3z2,q4z1x0,q11z0,q15z1,q16z0]
               .rcases ugX B (3) with q17z0|q17z1
                .linarith only[hf,b1,q16z1,q17z0]
                .rcases ugX C (1) with q18z0|q18z1
                 .linarith only[hf,hp,dt,bn,vn,so,a1,eqC,c1,eqL,dlow,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q11z0,q17z1,q18z0]
                 .linarith only[hf,hp,dt,bn,iv,so,an,eqC,c1,b1,dlow,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q11z0,q18z1]
           .linarith only[hf,hp,dt,bn,iv,so,a1,c1,eqL,b1,s0,dlow,det,q1z1x1,q2z2,q3z2,q4z1x0,q10z1,q11z1]
           .linarith only[hf,hp,d0,bn,iv,a1,c1,b1,s0,dlow,so2,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q11z2]
           .rcases q8z1 with q12z0|⟨q12z1x0,q12z1x1⟩
            .rcases ugX A (0) with q13z0|q13z1
             .linarith only[hf,hp,dt,iv,a1,c1,eqL,b1,er0,dlow,q1z1x1,q2z2,q3z2,q4z1x0,q7z1,q10z1,q12z0,q13z0]
             .rcases ugX S (0) with q14z0|q14z1
              .rcases ugX R (5) with q15z0|q15z1
               .linarith only[hf,eu,a0,er0,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x2,q13z1,q15z0]
               .rcases ugX ds (0) with q16z0|q16z1
                .rcases ugX A (2) with q17z0|q17z1
                 .linarith only[hf,hp,iv,a1,c1,eqL,b1,er0,dlow,q1z1x1,q2z2,q3z2,q4z1x0,q10z1,q12z0,q15z1,q16z0,q17z0]
                 .linarith only[hf,hp,iv,a0,c1,eqL,b1,dlow,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x2,q10z1,q12z0,q16z0,q17z1]
                .linarith only[hf,hp,bn,iv,a1,c1,eqL,b1,dlow,so2,q1z1x1,q2z2,q3z2,q4z1x0,q10z1,q11z3,q12z0,q14z0,q16z1]
              .linarith only[hf,hp,bn,iv,a1,c1,eqL,b1,s0,dlow,so2,q1z1x1,q2z2,q3z2,q4z1x0,q10z1,q11z3,q12z0,q14z1]
            .rcases ugX C (0) with q13z0|q13z1
             .linarith only[hf,eqC,c1,q12z1x0,q13z0]
             .rcases ugX G (2) with q14z0|q14z1
              .linarith only[hf,hp,dt,d0,bn,iv,an,eqG,eqC,b1,s0,dlow,so2,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q13z1,q14z0]
              .rcases ugX Lq (7) with q15z0|q15z1
               .linarith only[hf,hp,dt,d0,bn,iv,an,eqG,c1,eqL,b1,s0,dlow,so2,q1z1x1,q2z2,q3z2,q4z1x0,q14z1,q15z0]
               .rcases ugX B (3) with q16z0|q16z1
                .linarith only[hf,b1,q15z1,q16z0]
                .rcases ugX C (1) with q17z0|q17z1
                 .linarith only[hf,hp,dt,bn,vn,a1,eqC,c1,eqL,b1,s0,dlow,so2,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q16z1,q17z0]
                 .linarith only[hf,hp,dt,d0,bn,iv,an,eqC,c1,b1,s0,dlow,so2,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q17z1]
end
set_option maxHeartbeats 12000000 in
theorem uDiY (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
  (j:ℕ) (level:4<= j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) (hdr:rationalDerivative f=0):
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
  obtain ⟨v,hv⟩:=Int.dvd_iff_emod_eq_zero.mpr (fe x)
  rw[<- hr,hf,ord_pow x fn,pow,hv]
  exact ⟨v,by push_cast;ring⟩
 have ge:16<=((2^j:ℕ):ℤ):=by
  have h:(2:ℕ)^4<=2^j:=Nat.pow_le_pow_right (by decide) level
  exact_mod_cast h
 by_cases sm:j=4
 .subst j
  obtain ⟨f₈,sq⟩:=(uh9 f).mp hdr
  have f8n:f₈≠0:=by intro z;apply fn;rw[sq,z];simp
  have hf8:rho data=f₈^8:=by rw[hf,sq,<-pow_mul];rfl
  have pay72:=uCBD data input (Or.inr ge) J e Jn en df gPow dPow he f₈ f8n hf8
  by_cases dz:rationalDerivative f₈=0
  .left;left
   exact pay72 false (by simp [dz]) 202568 113359 84205 16375 54000 25000 44250 0 18125 0 0 (by decide) (by simp)
    (by decide) (by decide) 0 0 (fun _=>by simp)
    (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero,zero_add] using uCBL st)
  by_cases tiny:yDegree (terminalCoordinates A B r)<=7950
  .right;left
   have bill:=sum75 data input (Or.inr ge) J e Jn en df gPow dPow he f₈ f8n hf8 dz cut pole T₀ cn pn tn moved
   refine ⟨tiny,?_,?_,?_,?_,?_,?_⟩
   .have t:=bill 10000 0 11534 5818 2959 (-797) 4182 1010 1273 1123 8990 0 16800 1200
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp) (fun st _ _=>by linarith only[pay0 st])
    simpa using t
   .have t:=bill 10000 0 9810 5214 2799 (-511) 3765 738 1158 1093 8751 34 16991 0
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp) (fun st _ _=>by linarith only[pay1 st])
    simpa using t
   .exact pay72 true (by simp [dz]) 17 0 22 10 5 0 7 1 2 2 16 (by decide) (by simp)
     (by decide) (by decide) 0 0 (fun _=>by simp) (fun st=>by linarith only[payFit76 st])
   .have t:=bill 96 (-91) (-56) 50 30 (-80) 46 48 21 6 48 0 104 160
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp) (fun st _ _=>by linarith only[paySpan76 st])
    simpa using t
   .have t:=bill 1000000 0 655756 443544 263233 (-110551) 335355 91338 113583 99764 798112 7370 1485671 0
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp) (fun st _ _=>by linarith only[payWork76 st])
    simpa using t
   .by_cases lo:yDegree (terminalCoordinates A B r)<=4500
    .left
     refine ⟨lo,?_,?_,?_⟩
     .have t:=bill 148715 43068 118363 59555 37036 (-44888) 43855 3969 14078 15305 122444 1534 200000 53941
       (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp)
       (fun st mv hs=>by linarith only[hotPay78 st mv hs])
      simpa using t
     .have t:=bill 157059470456 0 275329741528 73681085305 63983785459 (-15589253852) 83378385151 17491926772 29091899538 0 0 0 0 184432632320
       (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp)
       (fun st mv _=>by linarith only[pay77_122_0 st mv])
      simpa using t
     .have t:=bill 1544955347800117440890194786775 0 2492233244922202014384310422450 812315270204039148395823074050 433801352257061858796332137175 (-73716579080112758929121600400) 585206919435852774636128511925 112561073129451837384458987575 179049284333833200438216974900 169834711948819105572076774850 1358677695590552844576614198800 4914438605340850595274773360 1034269887440470346149046565012 1319833201541213766121276811625
       (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp)
       (fun st mv _=>by linarith only[pay77_131_0 st mv])
      simpa using t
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
     exact lt_of_le_of_lt (by exact_mod_cast tiny : U.natDegree<=7950) (by decide)
    have mb (sites:Finset L):ucG.Mass (A.secondG B) U sites<=(M:ℤ):=by
     rcases ucG.pair76 A B 4 J e Jn en gPow dPow num sites (by decide) with wide|small|sharp
     .exact (not_le_of_gt yyHi (by exact_mod_cast wide)).elim
     .exact (not_lt_of_ge yyLo (by exact_mod_cast small)).elim
     change 4096*ucG.Mass (A.secondG B) U sites<=2097152+2131*(U.natDegree:ℤ) at sharp
     unfold M
     omega
    have upper (z:ℤ) (zp:0<=z) (sites:Finset L):
      (z:ℚ)*ucG.Mass (A.secondG B) U sites<=(z:ℚ)*(M:ℚ):=by
     have q:=Int.cast_le (R:=ℚ).mpr (mb sites)
     push_cast at q
     exact mul_le_mul_of_nonneg_left q (by exact_mod_cast zp)
    refine ⟨M,(lt_of_not_ge lo).le,?_,?_,?_,?_,?_⟩
    .rw[<-umx (A:=A) (B:=B) (r:=r)]
     change 4096*(M:ℚ)<=2097152+2131*U.natDegree
     exact_mod_cast (show 4096*M<=2097152+2131*U.natDegree by unfold M;omega)
    .refine row 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 8919848 (by decide) (by simp) (by decide) (by decide)
       7235792 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using paySmall76 st)
     intro sites
     simpa only[Int.cast_ofNat] using upper 7235792 (by decide) sites
    .refine row 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 3726608 (by decide) (by simp) (by decide) (by decide)
       2886696 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using uAuW st)
     intro sites
     simpa only[Int.cast_ofNat] using upper 2886696 (by decide) sites
    .have t:=bill 41777892656867970424 0 73167884274484477912 19590458698527552345 16993483438714686611 17392159557774143844 22187433958340418079 4967662019763612788 7790925779438597202 0 0 0 0 50808062696946721280
      (by decide) (by decide) (by decide) (by decide) 22133533077675637952 _ (upper 22133533077675637952 (by decide))
      (fun st mv _=>by linarith only[pay77_122_1 st mv])
     simpa using t
    .have t:=bill 513200406377687587941652037 0 835041973176773561224145610 272227257742983454238377050 145293728845403326373695755 315974163470322678320327769 196067140404435377519568273 37626839078064824578945899 59953511532943650400379748 56893478208306450648877338 455147825666451605191018704 1632017773139839867467952 0 382284398877998811484207424
      (by decide) (by decide) (by decide) (by decide) 344508955031346716172678895 _ (upper 344508955031346716172678895 (by decide))
      (fun st mv _=>by linarith only[pay77_131_1 st mv])
     simpa using t
  left;right
  have row:=pay72 true (by simp [dz])
  by_cases large:33100 <= yDegree (terminalCoordinates A B r)
  .right;right
   refine ⟨large,?_⟩
   exact row 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 1836806000 (by decide) (by simp) (by decide) (by decide)
     0 0 (fun _=>by simp)
     (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero] using uCBE st)
  have num:2^4*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.uln B input.bn input.width).2
   rw[gPow,natDegree_pow] at d
   exact d
  by_cases mid:17248 <= yDegree (terminalCoordinates A B r)
  .right
   left
   refine ⟨mid,?_⟩
   refine row 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 3726608 (by decide) (by simp) (by decide) (by decide)
     2886696 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using uAuW st)
   intro sites
   rw[<-umx (A:=A) (B:=B) (r:=r)] at large mid ⊢
   rcases ucG.uA2fStrict A B J e Jn en gPow dPow num sites with high|⟨_,low|sharp⟩
   .exact False.elim (large (by exact_mod_cast (le_trans (by decide : (33100:ℤ)<=36000) high)))
   .exact False.elim ((not_lt_of_ge mid) (by exact_mod_cast low))
   have qlow:=Int.cast_le (R:=ℚ).mpr sharp
   push_cast at qlow ⊢
   linarith only[qlow]
  left
  let U:=alphaY (C A.eta) B.num B.den
  let M:ℕ:=(2097152+2131*U.natDegree)/4096
  have yyLo:7950<=U.natDegree:=by
   rw[<-umx (A:=A) (B:=B) (r:=r)] at tiny
   exact_mod_cast (lt_of_not_ge tiny).le
  have yyHi:U.natDegree<17248:=by
   rw[<-umx (A:=A) (B:=B) (r:=r)] at mid
   exact_mod_cast (lt_of_not_ge mid)
  have mb (sites:Finset L):ucG.Mass (A.secondG B) U sites<=(M:ℤ):=by
   rcases ucG.pair76 A B 4 J e Jn en gPow dPow num sites (by decide) with wide|small|sharp
   .exact (not_le_of_gt yyHi (by exact_mod_cast wide)).elim
   .exact (not_lt_of_ge (le_trans (by decide : (4500:ℕ)<=7950) yyLo) (by exact_mod_cast small)).elim
   change 4096*ucG.Mass (A.secondG B) U sites<=2097152+2131*(U.natDegree:ℤ) at sharp
   unfold M
   omega
  have upper (z:ℤ) (zp:0<=z) (sites:Finset L):
    (z:ℚ)*ucG.Mass (A.secondG B) U sites<=(z:ℚ)*(M:ℚ):=by
   have q:=Int.cast_le (R:=ℚ).mpr (mb sites)
   push_cast at q
   exact mul_le_mul_of_nonneg_left q (by exact_mod_cast zp)
  refine ⟨M,?_,?_⟩
  .rw[<-umx (A:=A) (B:=B) (r:=r)]
   change 7950<=(U.natDegree:ℚ) /\ 4096*(M:ℚ)<=2097152+2131*U.natDegree
   exact_mod_cast (show 7950<=U.natDegree /\ 4096*M<=2097152+2131*U.natDegree by
    unfold M
    omega)
  .refine ⟨?_, ?_, ?_, ?_⟩
   .refine row 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 8919848 (by decide) (by simp) (by decide) (by decide)
      7235792 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using paySmall76 st)
    intro sites
    simpa only[Int.cast_ofNat] using upper 7235792 (by decide) sites
   .refine row 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 3726608 (by decide) (by simp) (by decide) (by decide)
      2886696 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using uAuW st)
    intro sites
    simpa only[Int.cast_ofNat] using upper 2886696 (by decide) sites
   .exact row 17 0 22 10 5 0 7 1 2 2 16 (by decide) (by simp) (by decide) (by decide) 0 0 (fun _=>by simp)
      (fun st=>by linarith only[payFit76 st])
   .exact row 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 1836806000 (by decide) (by simp) (by decide) (by decide)
      0 0 (fun _=>by simp) (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero] using uCBE st)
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
