import ProximityPrize.SubmissionBinaryLower.Charge32Extra71
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.Extra53

set_option linter.all false

section UnitNativeEven53
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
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
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤33:=by omega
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
  have low:512≤ T:=by unfold T;omega
  have high:T≤4352:=by unfold T;omega
  have step:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
  obtain ⟨u,v⟩:=f.axes rfl step cc
  apply grid u v (flat S) 2 1 0 330 5 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0∨j.val=1:=by omega
   have hj':j'.val=0∨j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
    simp only[hj,hj',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
end NewGrid
structure Caps47 (H z y m:ℤ):Prop extends Caps46 H z y m where
 level16_64:H=16→31000≤y∨192*m≤2097152+67*y
 level64_47:H=64→(y≤8320∧5*m≤8192+3*y)∨65536+z≤8*y
 level32_51:H=32→y≤15744→384*m≤2097152+16*z+131*y
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_eq47 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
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
 ·intro hh
  have h4:j=4:=pow_eq47 _ 4 hh
  subst j
  exact joint16_64 A B J e jn en gd ed num sites
 ·intro hh
  have h6:j=6:=pow_eq47 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (linear_degree emb low6 7 degreeCheck67low6.1 degreeCheck67low6.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  by_cases large:65536+B.den.natDegree≤8*U.natDegree
  ·exact .inr (by omega)
  have old:=(caps46 A B 6 J e jn en gd ed num sites).level64_46 (by decide)
  change ((U.natDegree:ℤ)≤8320∧3*Mass (A.secondG B) U sites≤8448+(U.natDegree:ℤ))∨65536+(B.den.natDegree:ℤ)≤8*(U.natDegree:ℤ) at old
  refine .inl ⟨by omega,?_⟩
  by_cases sm:S.U.natDegree≤4096
  ·have:=bound _ (f.witness (f.direct _ le_rfl))
   omega
  by_cases md:S.U.natDegree<4480
  ·have:=bound _ (f.witness (mid47 f (by omega) md))
   omega
  omega
 ·intro hh hy
  have h5:j=5:=pow_eq47 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 degreeCheck67low5.1 degreeCheck67low5.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree≤8192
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
end ProximityPrize.SubmissionBinaryLower.B6444Jet
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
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
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
private theorem nodal66 (data:A.TerminalData B r) (x:L) (m:ℤ) {kind:TerminalSiteKind}
 (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.secondNumerator → n.finalSource=0 → 0<n.firstNumerator → n.initialSource=0:=by
 intro n hg hz ha
 have away:kind.isNode=0:=by
  have node:=pr.originY1
  change kind.isNode=1 → n.finalSource=(if 0<n.secondNumerator then 1 else 0) at node
  rw[if_pos hg,hz] at node
  have cases0:kind.isNode=0∨kind.isNode=1:=by cases kind <;> decide
  omega
 have loc:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
 have cp:IsCoprime A.G A.layer.den:=by
  obtain ⟨u,v,h⟩:=A.layer.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine ⟨u*iv,v-u*iv*A.nu,?_⟩
  unfold NativeAlphaData.G alphaG
  calc
   _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
   _=_:=by rw[unit,mul_one,h]
 have mn:Ndom≠0:=by
  intro z
  have h:=B6407ExteriorNative.locator_degree
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (planeMap Ndom))=0:=site.site_values.1.trans away
 change 0<ord x (ext (planeMap A.G)) at ha
 change ord x (ext (planeMap A.Y))=0
 rw[extended_polynomial_order] at ha O ⊢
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
abbrev EvenSmall53 (x:ℕ→ℚ) (z db dt back δ:ℚ):Prop:=
 EvenSmall51 x z ∧ Point39.Witness53 .even 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
   (uDegree x) (yDegree x) (x 4+x 5) (x 5) (x 6) (x 8-z)
def EvenProof53 (x:ℕ→ℚ) (z db dt back δ:ℚ):Prop:=
 ∃P:ℤ,Point39.Levels53 P∧32≤P ∧
  Point39.Witness53 .even P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z)
theorem evenNativeCore72 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:TSupport51 data cut pole T₀)
  (j:ℕ) (level:4≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (hpower:EvenPowers47 data j)
  : let x:=terminalCoordinates A B r
    let z:=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)
    Point39.Witness53 .even (min ((2^j:ℕ):ℤ) 2048) cut.natDegree pole.natDegree
      (rebate49 D cut pole) T₀.natDegree (x 14) ((x 18-x 19)/2) (x 10)
      (uDegree x) (yDegree x) (x 4+x 5) (x 5) (x 6) (x 8-z):=by
 dsimp only[uDegree,yDegree]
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
   (terminalSupport y ∪ (alphaThreeSites D ∪ orderOneSites D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset) ∪ terminalSupport db) ∪ (terminalSupport dt ∪ terminalSupport ds)
 let joint:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have sds:terminalSupport ds ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgds:spatialDegree ds=T₀.natDegree:=by rw[spatialDegree_extend jK _ (plane_ne tn)]; exact spatialDegree_algebraMap _
 have sdb:terminalSupport db ⊆ sites:=by intro x hx;simp[sites,hx]
 have sdt:terminalSupport dt ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgdb:spatialDegree db=cut.natDegree:=by rw[spatialDegree_extend jK _ (plane_ne cn)]; exact spatialDegree_algebraMap _
 have dgdt:spatialDegree dt=pole.natDegree:=by rw[spatialDegree_extend jK _ (plane_ne pn)]; exact spatialDegree_algebraMap _
 have sg:terminalSupport g ⊆ sites:=by intro x hx; simp[sites,hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx; simp[sites,hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx; simp[sites,hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx; simp[sites,hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx; simp[sites,hx]
 have sv:alphaThreeSites D ⊆ sites:=by intro x hx; simp[sites,hx]
 have sb:orderOneSites D ⊆ sites:=by intro x hx; simp[sites,hx]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx; simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[extended_polynomial_order]; omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[terminal_sum_degree (ext lead) sites sa,spatialDegree_extend jK lead (plane_ne D.g2_ne_zero)]
  exact spatialDegree_algebraMap _
 have bd:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by exact_mod_cast refund49_sum D cut pole sites
 have low:=sum_allowance_le D sites
 have charge:=second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=wall1_global_degrees data input.bn input.qn input.q2 input.width
 obtain ⟨mn,dz,dy,dc⟩:=sourceParts53 A B input.bn input.width j J e gPow dPow sites
 have caps:=B6444Jet.joint53 A B j J e Jn en gPow dPow num43 sites
 have extraFlat71:=B6444Jet.charge32x71
   (fun f h y=>B6444Jet.Flat71.flatJoint71 (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow num43 sites
 let U:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have later (P:ℤ) (d':Point39.Line53) (lev:Point39.Level53 P H)
   (eligible:Point39.Eligible53 .even P d') (x:L) (_:x∈sites):
   0≤d'.val (ord x k-2*ord x db-ord x dt) (2*ord x d+ord x y-ord x db-ord x dt-ord x ds)
    (ord x y) (ord x g-ord x rv+ord x db-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dt) (ord x g)
    (terminalDerivativeCharge j J x) (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x)
    (refund49 D cut pole x:ℤ) (2*ord x ds) 0 0 0 0 (if 0<ord x g then ord x y else 0):=by
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=terminal_power_order j J Jn x
  have hz:=terminal_power_order j e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:terminalDerivativeCharge j J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change terminalDerivativeCharge j J x =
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
  have bcz:kind=.zero → orderOneCredit D x=0:=by intro h;subst kind;exact zero_site47 atSite
  obtain ⟨hh,h16,_,_⟩:=H_properties j level
  have one:=one_le_allowance (D:=D) x
  rw[ai] at one
  have one0:0≤orderOneCredit D x:=by unfold orderOneCredit;split<;>decide
  have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.cap input.primitive x
  rw[ai,av] at hs
  have direct:=data.direct53 input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite cut pole pr
  have ticket:=data.ticket53 input.p2 input.q2 input.r2 cut pole x atSite pr input.bn input.qn direct
  have valid:=eligible.2.2.2
  rw[ite_eq_left rfl] at valid
  obtain ⟨dz',_,good⟩:=valid
  have val:=(moved x m kind atSite pr).even53 pr one0 one bcz hs (Int.natCast_nonneg _) ticket
   hh h16 hGdiv hc km dz' lev good (nodal66 data x m atSite pr)
  simp only[Point39.Line53.atSite,Point39.Line53.val,dz',zero_mul] at val ⊢
  exact val
 have claim:=Point39.aggregate53 (m:=.even) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=((D.gj 2).natDegree:ℤ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ))
  (S:=0) (x:=0) («L»:=0) caps extraFlat71 (by positivity) mn charge (by simp;positivity) dz dy dc
  (dvd_zero _) hk low bd (Or.inr rfl) (by simp[Point39.Fee53]) (by
   intro P d' lev eligible
   have valid:=eligible.2.2.2
   rw[ite_eq_left rfl] at valid
   have total:=Finset.sum_nonneg (later P d' lev eligible)
   have zero:=valid.1
   simp only[Point39.Line53.val,zero,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree g sites sg,terminal_sum_degree rv sites sr,terminal_sum_degree k sites sk,
    terminal_sum_degree d sites sd,terminal_sum_degree y sites sy,sum_three_credit D input.cap sites sv,
    sum_one_credit D sites sb,osum,asum,terminal_sum_degree db sites sdb,terminal_sum_degree dt sites sdt,
    terminal_sum_degree ds sites sds,dgdb,dgdt,dgds,Finset.sum_const_zero] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold U at claim
 push_cast at claim
 rw[denominator_coordinate (A:=A) (B:=B) (r:=r),
  source_coordinate (A:=A) (B:=B) (r:=r),
  u_coordinate (A:=A) (B:=B) (r:=r)] at claim
 simp only[terminalCoordinates] at claim ⊢
 push_cast
 exact claim
theorem evenNative53 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:TSupport51 data cut pole T₀)
  (j:ℕ) (level:4≤j) (large:32≤((2^j:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (hpower:EvenPowers47 data j)
  : EvenProof53 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (rebate49 D cut pole) T₀.natDegree:=by
 have levels:=(Point39.choose53 j _ rfl large).1
 exact ⟨_,levels,le_min large (by decide),
   evenNativeCore72 data input cut pole T₀ cn pn tn moved j level J e Jn en df gPow dPow hpower⟩
theorem third53 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:TSupport51 data cut pole T₀)
  (j:ℕ) (level:4≤ j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) (hdr:rationalDerivative f=0):
  EvenSmall53 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (rebate49 D cut pole) T₀.natDegree ∨
  EvenProof53 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (rebate49 D cut pole) T₀.natDegree:=by
 have fn:f≠0:=by
  intro z
  exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have he:EvenPowers47 data j:=by
  have fe: ∀ x:L,ord x f % 2=0:=
   (ratModel_root_relations f fn).2.2.2.2.2.1 hdr
  intro x m kind pr
  dsimp only
  have hr:=rho_order data x m pr
  dsimp only at hr
  have pow:(2:ℕ)^j=2^(j-2)*4:=by
   rw[← show (2:ℕ)^2=4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  obtain ⟨v,hv⟩:=Int.dvd_iff_emod_eq_zero.mpr (fe x)
  rw[← hr,hf,ord_pow x fn,pow,hv]
  exact ⟨v,by push_cast;ring⟩
 have ge:16≤((2^j:ℕ):ℤ):=by
  have h:(2:ℕ)^4≤2^j:=Nat.pow_le_pow_right (by decide) level
  exact_mod_cast h
 have row:=even_global47 data input j (Or.inr ge) J e Jn en df gPow dPow he
 by_cases sm:j=4
 ·subst j
  left
  refine ⟨?_,evenNativeCore72 data input cut pole T₀ cn pn tn moved 4 level J e Jn en df gPow dPow he⟩
  by_cases large:31600 ≤ yDegree (terminalCoordinates A B r)
  ·right;right
   refine ⟨large,?_⟩
   exact row 365 (-70) 410 176 163 287 189 13 39 (by decide) (by decide)
     0 0 (fun _=>by simp)
     (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using AstraLog6430.evenHigh16_70 (P:=16) rfl st)
  have num:2^4*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.second_G_degree B input.bn input.width).2
   rw[gPow,natDegree_pow] at d
   exact d
  by_cases mid:13520 ≤ yDegree (terminalCoordinates A B r)
  ·right
   left
   refine ⟨mid,?_⟩
   refine row 11472 0 11038 4829 4204 6533 5454 967 1875 (by decide) (by decide)
     7217 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using AstraLog6430.evenMid16_71 st)
   intro sites
   rw[←source_coordinate (A:=A) (B:=B) (r:=r)] at large ⊢
   rcases B6444Jet.joint16Pair71 A B J e Jn en gPow dPow num sites with high|low
   ·exact False.elim (large (by exact_mod_cast high))
   have qlow:=Int.cast_le (R:=ℚ).mpr low.1
   push_cast at qlow ⊢
   linarith only[qlow]
  left
  refine ⟨le_of_not_ge mid,?_⟩
  refine row 11472 0 11038 4829 4204 3354 5454 967 1875 (by decide) (by decide)
    4038 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using AstraLog6430.evenLow16_70 (P:=16) rfl st)
  intro sites
  rw[←source_coordinate (A:=A) (B:=B) (r:=r)] at mid ⊢
  rcases B6444Jet.joint16Low71 A B J e Jn en gPow dPow num sites with high|low
  ·exact False.elim (mid (by exact_mod_cast high))
  have qlow:=Int.cast_le (R:=ℚ).mpr low
  push_cast at qlow ⊢
  linarith only[qlow]
 have lvl:32≤((2^j:ℕ):ℤ):=by
  have hp:(32:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 5≤j by omega)
  exact_mod_cast hp
 exact Or.inr (evenNative53 data input cut pole T₀ cn pn tn moved j level lvl J e Jn en df gPow dPow he)
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitNativeEven53

section UnitStrong53
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R
def Strong53 (x:ℕ→ℚ) (z db dt back δ:ℚ):Prop:=
 ((wall1RowI x∧lossE x∧Point39.Extra53 db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)) ∨
 (wall1RowIII x∧lossEven72 x∧(EvenSmall53 x z db dt back δ ∨ EvenProof53 x z db dt back δ))) ∨
 (wall1RowI x∧lossE x∧(Point39.Witness53 .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) ∨
  Point39.Witness53 .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)))
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitStrong53
