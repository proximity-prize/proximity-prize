import ProximityPrize.SubmissionBinaryLower.Even64Extra72
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
structure EvenRulesCut72 (P:ℤ) (d:Line53):Prop where
 zero:∀ {k r e w a H c b v i p T u o f:ℤ},
  Frame53 k r e w a H 0 c b v i p T u 0 0 0 → Level53 P H → H∣2*(k-r+w) →
  Zero53 k r e w v i → Mode53.even.zero H (k-r+w) 0 0 0 0 →
  0≤o → 0≤f → T-2≤f →
  (T≤1 ∨ 3≤T ∨ e≤0 ∨ k≤0 ∨ 2≤k ∨ r≤2 ∨ 4≤r ∨ w≤1 ∨ 3≤w ∨ 1≤ i) →
  0≤d.price k r e w a 0 c b v i p T u 0 0 o f 0
 small:∀ {k r e w a H G c b v i p T u o f:ℤ},
  Frame53 k r e w a H G c b v i p T u 0 0 0 → Level53 P H → H∣2*(k-r+w) →
  H≤G → i+v≤e → w≤r+i → 0≤o → 0≤f → T-2≤f →
  (T≤0 ∨ e=i) → (e≤0 ∨ a≤0 ∨ 1≤ i ∨ 1≤v ∨ 1≤o) →
  0≤d.price k r e w a G c b v i p T u 0 0 o f e
 main:∀ {k r e w a H G c b v i p T u o f:ℤ},
  Frame53 k r e w a H G c b v i p T u 0 0 0 → Level53 P H → H∣2*(k-r+w) →
  EvenHigh66 k r e w a H G b v i T → 0≤o → 0≤f → T-2≤f →
  (T≤0 ∨ e=i) → (e≤0 ∨ a≤0 ∨ 1≤ i ∨ 1≤v ∨ 1≤o) →
  0≤d.price k r e w a G c b v i p T u 0 0 o f e
def EligibleCut72 (P:ℤ) (d:Line53):Prop:=
 0≤d.n ∧ 0≤d.p ∧ 0≤d.l ∧ 0≤d.x ∧ 0≤d.s ∧ d.z=0 ∧ d.l=0 ∧ EvenRulesCut72 P d
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39 B6407NativePlace
open B6401Params B6407Table4Common B6407TerminalResultant
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem cutExclusion72 {kind:TerminalSiteKind} {n:TerminalPointNumbers} {B m:ℤ}
  (pr:TerminalPointRows kind n) (raw:TPoint47 1 kind n B m)
  (il:kind.lowAllowance=0) (e:n.finalSource=1) (g:n.secondNumerator=0)
  (h1:n.determinantRoot=3) (h2:n.terminalDenominator=2) (h3:n.firstDirection= -2):False:=by
 have a:=raw.a
 have b:=raw.b
 have d:=raw.deta
 have p:=pr.first_factor
 have q:=pr.first_source_simple
 have r:=pr.second_factor
 have u:=pr.D_eq
 have v:=pr.cross_polynomial_nonneg
 have y:=pr.wronskian
 have x:=pr.first_numerator_nonneg
 have l:=pr.phi_eq
 have k:=pr.w_eq
 have f:=pr.polar_eq
 have t:=pr.polar_triangle
 omega
private theorem edgeCut72 {a h o y g G p m K w r:ℤ}
  (s:TShape47 0 a h o y g G 0 p m K w r)
  (src:0<g → y=0) (gp:0<G) (hw:r<w)
  (we:w=2*G+a-r) (up:w≤2*r) (hi:4*G+4*r<5*w):a%4=0:=by
 have pg:p<G:=by
  by_contra! ge
  exact (not_le.mpr hw) (s.atFar gp ge).2
 have gg:=(s.cross gp).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have he:=s.mid
 have mp:=s.midpay
 have par:=s.parity
 have me:=s.factor
 have yo:=s.org
 have gn:=s.num
 have bound:w≤m:=by omega
 have zero:h=0:=by
  by_contra ne
  have tight:4*((max 0 (o+2*g-(m+1)/2-h-0)+1)/2)≤2*r-w:=by omega
  omega
 have gp0:0<g:=by omega
 have zy:=src gp0
 omega
theorem TMove51.evenCut72 {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:TMove51 db dt δ kind n) (pr:TerminalPointRows kind n)
  (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (pn:0≤cash) (ticket:Ticket53 kind n db dt cash)
  {H c:ℤ} (hH:16≤H) (h16:16∣H)
  (hGdiv:H∣n.secondNumerator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  {P:ℤ} {d:Line53} (dz:d.z=0) (lev:Level53 P H) (valid:EvenRulesCut72 P d)
  (src:0<n.secondNumerator → n.finalSource=0 → 0<n.firstNumerator → n.initialSource=0)
  {o f:ℤ} (nmin:0≤o) (tmin:0≤f) (tp:2*δ-2≤f)
  (credit:0<n.secondNumerator → n.finalSource=1 → 0<n.leading → kind.lowAllowance=0 →
   kind.threeCredit=0 → 1≤o):
  0≤d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c 0 o f:=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.place53 pr bc0 bci bcz so pn ticket
 apply Line53.lift ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have hd:H∣2*(k-r+w):=by rw[kt];exact km
 obtain ⟨cn,hcases,_⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:Frame53 k r e w a H G c bc v i cash (2*δ) (δ%2) 0 0 0:=
  pl.frame hH h16 hGdiv hc cn bc0 bci le_rfl (by omega) (by omega) lim
 suffices vv:0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) 0 0 o f
   (if 0<G then e else 0) by
  simpa only [Line53.price,Line53.val,dz,zero_mul] using vv
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  rw[gz] at fr ⊢
  rw[ite_eq_right (lt_irrefl _)]
  have no2:2*δ≤1 ∨ 3≤2*δ ∨ e≤0 ∨ k≤0 ∨ 2≤k ∨ r≤2 ∨ 4≤r ∨ w≤1 ∨ 3≤w ∨ 1≤ i:=by
   have e1:=pr.second_source_simple
   have il:=pl.low.1
   clear * - e1 il mv pr gz
   by_contra! h
   dsimp only [k,r,e,i,w,G] at h gz
   rcases mv with ⟨_,_,hd⟩|⟨_,hd,_⟩|⟨b0,t0,B,m,raw⟩
   ·omega
   ·omega
   have eqδ:δ=1:=by omega
   subst δ
   exact cutExclusion72 pr raw (by omega) (by omega) gz (by omega) (by omega) (by omega)
  refine valid.zero fr lev hd st ?_ nmin tmin tp no2
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H
  obtain ⟨s,hs⟩:=hd
  rcases (show s=0∨1≤s∨s≤ -1 by omega) with hr|hr|hr
  ·left;rw[hr,mul_zero] at hs;omega
  ·right;left;nlinarith only[hs,hr,hH]
  right;right;nlinarith only[hs,hr,hH]
 have hg:H≤G:=by clear * - ge hH;omega
 have gp:0<G:=by omega
 have ie: i+v≤e:=(pl.pos gp).1
 have mc:2*δ≤0 ∨ e=i:=by
  rcases mv with ⟨_,_,hd⟩|⟨_,hd,_⟩|⟨b0,t0,B,m,raw⟩
  ·left;omega
  ·left;omega
  right
  rcases (show kind.isNode=0∨kind.isNode=1 by cases kind <;> decide) with h|h
  ·exact (pr.exteriorY1 h gp).trans (h.symm.trans raw.low)
  ·have ef:=pr.originY1 h
   rw[if_pos gp] at ef
   exact ef.trans (h.symm.trans raw.low)
 have shape:e≤0 ∨ a≤0 ∨ 1≤ i ∨ 1≤v ∨ 1≤o:=by
  have ep:=pr.second_source_simple
  have il:=pl.low.1
  have vl:=pl.low.2.1
  have aa:=(eq gp).2
  have dt0:0≤dt:=by
   have hp:=pr.leading_nonneg
   rcases mv with ⟨_,h,_⟩|⟨h,_,_⟩|⟨_,h,B,m,raw⟩
   ·omega
   ·omega
   ·have hp':=raw.pos;omega
  have d0:0≤δ:=by
   rcases mv with ⟨_,_,h⟩|⟨_,h,_⟩|⟨_,_,B,m,raw⟩
   ·omega
   ·omega
   ·have hp:=raw.pos;omega
  clear * - ep il vl aa dt0 d0 credit gp
  by_contra! h
  dsimp only [e,v,i] at h
  have no:=credit gp (by omega) (by omega) (by omega) (by omega)
  omega
 rw[ite_eq_left gp]
 by_cases up:w≤r+i
 ·exact valid.small fr lev hd hg ie up nmin tmin tp mc shape
 have hw:r<w:=by have t:0≤ i:=pl.low.1;clear * - up t;omega
 obtain ⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) hw (.inr (lt_of_not_ge up))
 have edge:i=0 → e=0 → 2*δ=0 → 4*G+4*r<5*w → a%4=0:=by
  intro il yl tl hi
  have d0:δ=0:=by omega
  have free:db=0∧dt=0:=by
   rcases mv with mv|⟨_,_,raw⟩|⟨_,_,_,_,raw⟩
   ·exact ⟨mv.1,mv.2.1⟩
   ·exact (absurd raw.noG (ne_of_gt gp))
   ·have :=raw.pos;omega
  have aa:=(eq gp).2
  have vn:0≤v:=pl.low.2.1
  have up0:w≤2*r:=by clear * - w2 vn il;omega
  have hh:=plainShape52 pr
  change kind.lowAllowance=0 at il
  change n.finalSource=0 at yl
  rw[il,yl] at hh
  have a0:a=n.leading:=by clear * - aa free d0;omega
  rw[a0]
  apply edgeCut72 hh (src gp yl) gp
  all_goals
   clear * - free d0 yl a0 hi hw up0 wq
   dsimp only[G,w,r] at *
   omega
 exact valid.main fr lev hd ⟨⟨hg,ie,hw,wq,w2,w5⟩,edge⟩ nmin tmin tp mc shape 
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 3000000
set_option maxRecDepth 5400
def CutWitness72 (P:ℤ) (db dt back δ R z K U y low b v a N F:ℚ):Prop:=
 ∃j c x S:ℚ,Band53 P z y j c x∧Fee53 .even z y (8*z+2*K-4*U-4*R) S ∧
  (y≤6400 ∨ 9472≤y ∨ (6528≤y ∧ y≤9344 ∧ 255*j≤11252+128*y)) ∧
  (∀ d:Line53,Eligible53 .even P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S) ∧
  (∀ d:Line53,EligibleCut72 P d → 0≤d.total P db dt back δ R z K U y low b v a j c N F)
theorem lineSumCut72 {N P db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hx:x≤N)
  (d:Line53) (eligible:EligibleCut72 P d)
  (sum:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j):
  0≤d.total P db dt back δ R z K U y low b v a j c N S:=by
 obtain ⟨hn,hb,hd,hx0,_,_,hl,_⟩:=eligible
 have ll:d.l*L≤d.l*(-P):=by
  rw[hl,zero_mul,zero_mul]
 have up:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) N S j:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hx hx0,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[← hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem aggregateCut72 {xAux N F H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (caps:B6444Jet.Joint53 H z y j) (extra:H=32→y=2048→z=0→j≤1800∨c≤0) (zn:0≤z) (mn:4*z+2*H≤y)
  (cc:4*c≤4*z+y) (xx:4*x≤8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -H∨Mode53.even=.even)
  (hx:xAux≤N)
  (sharp:y≤6400 ∨ 9472≤y ∨ (6528≤y ∧ y≤9344 ∧ 255*j≤11252+128*y))
  (fee:Fee53 .even z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sum:∀(P:ℤ) (d:Line53),Level53 P H → Eligible53 .even P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
  (sumCut:∀(P:ℤ) (d:Line53),Level53 P H → EligibleCut72 P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L xAux F j):
  CutWitness72 (min H 2048) db dt back δ R z K U y low b v a N F:=by
 refine ⟨j,c,x,S,band53 caps extra zn mn cc xx dz dy dc dx,fee,by exact_mod_cast sharp,?_,?_⟩
 have lev:Level53 (min H 2048) H:=by unfold Level53;split<;>omega
 ·intro d eligible
  refine lineSum53 hk hi hp ?_ lev d eligible (sum _ d lev eligible)
  exact hl.imp_left (fun h=>le_trans h (neg_le_neg (min_le_left _ _)))
 ·have lev:Level53 (min H 2048) H:=by unfold Level53;split<;>omega
  intro d eligible
  exact lineSumCut72 hk hi hp hx d eligible (sumCut _ d lev eligible)
 
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
section UnitJCut72
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial
open scoped Classical BigOperators
noncomputable section
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem jointCut72 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^6)) (ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  (U.natDegree:ℤ)≤6400 ∨ 9472≤(U.natDegree:ℤ) ∨ (6528≤(U.natDegree:ℤ) ∧
   (U.natDegree:ℤ)≤9344 ∧ 255*Mass (A.secondG B) U sites≤11252+128*(U.natDegree:ℤ)):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=prepareFresh64 A B 6 J e jn en gd ed num sites low6 high6 8192
  (by decide) (linear_degree emb low6 7 degreeCheck67low6.1 degreeCheck67low6.2) split6
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 by_cases sm:S.U.natDegree≤6400
 ·left;omega
 by_cases far:9472≤S.U.natDegree
 ·right;left;omega
 right;right
 have hd:(linear emb high6).natDegree=8192:=linear_degree emb high6 13 degreeCheck67high6.1 degreeCheck67high6.2
 have u0:=f.witness (Uniform53.price6a emb f (by omega) (by omega))
 let B0:=(9258+132*S.U.natDegree)/256
 have u1:=f.layer64 sep hd u0 36 1066 132 256 B0 (by omega)
   (by omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
 let B1:=(11252+128*S.U.natDegree)/255
 have u2:=f.layer64 sep hd u1 36 3060 128 255 B1 (by omega)
   (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
   (by unfold B1;omega) (by decide)
 have v:=bound _ u2
 unfold B1 at v
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitJCut72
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
namespace Cut72
open B6401KerDOrders in
private theorem odd65 (D:KerD45Data) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x ∧
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.f0_coeff_odd 1).trans (B6407ExteriorNative.gj_derivative D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.f0_coeff_odd 2).trans (B6407ExteriorNative.gj_derivative D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem double_zero65 (v:K[X]) (x:K) (n:v≠0) (h:2≤ v.rootMultiplicity x):
  v.eval x=0∧v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def exceptionalGrid64 (D:KerD45Data):Finset L:=
 (narrowSites65 D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def e8Credit64 (D:KerD45Data) (x:L):ℤ:=
 if x∈exceptionalGrid64 D then 1 else 0
theorem creditSum64 (S:Finset L):
  ((∑ x∈S,e8Credit64 D x:ℤ):ℚ)≤terminalCoordinates A B r 20:=by
 unfold e8Credit64
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈exceptionalGrid64 D)⊆exceptionalGrid64 D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(exceptionalGrid64 D).card=(narrowSites65 D).card:=by
  rw[exceptionalGrid64,Finset.card_map]
 rw[eq] at le
 change _ ≤ ((narrowSites65 D).card:ℚ)
 exact_mod_cast le
theorem sourceCredit64 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hg:0<ord x (ext (planeMap (A.secondG B)))) (he:ord x (ext (A.terminalY B))=1)
  (ha:0<ord x (ext (planeMap (D.gj 2)))) (hi:squarePolarAllowance D x=0) (hv:alphaThreeCredit D x=0):
  1≤e8Credit64 D x:=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨me,ai,av⟩:=atSite.site_values
 rw[ai] at hi
 rw[av] at hv
 cases atSite with
 | exterior away =>
  have no:ord x (ext (A.terminalY B))=0:=pr.exteriorY1 rfl hg
  exact False.elim (zero_ne_one (no.symm.trans he))
 | high i atNode two reg =>
  have no:ord x (ext (planeMap (D.gj 2)))=0:=pr.high_leading rfl
  exact False.elim ((ne_of_gt ha) no)
 | exception i atNode ex =>
  let pnt:=data.pointNumbers x m
  change TerminalPointRows .exception pnt at pr
  change pnt.finalSource=1 at he
  change 0<pnt.leading at ha
  have step:2≤pnt.leading ∨ 1≤pnt.middle:=by
   have c:0≤pnt.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using pr.source_lower
   have odd:=pr.second_factor
   have split:=pr.first_factor
   have bit:=pr.first_source_simple
   clear * - ha c odd split he bit
   omega
  have native:i∈nativeExceptionalTwoSites D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩
  rw[nativeExceptionalTwoSites_fibre] at native
  have cond:i∈narrowSites65 D:=by
   obtain ⟨two,bad⟩:=(Finset.mem_filter.mp native).2
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,bad,?_⟩
   rcases step with high|high
   ·right
    have lead:2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
     change 2≤ord x (ext (planeMap (D.gj 2))) at high
     rw[atNode,extended_polynomial_order,←eq_rootMultiplicity_map (algebraMap K L).injective] at high
     exact_mod_cast high
    exact (odd65 D _).2.trans (double_zero65 _ _ D.g2_ne_zero lead).2
   ·left
    have mid:2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
     change 1≤ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)) at high
     change ord x (ext (planeMap Ndom))=1 at me
     rw[me,atNode,extended_polynomial_order,←eq_rootMultiplicity_map (algebraMap K L).injective] at high
     omega
    exact (odd65 D _).1.trans (double_zero65 _ _ input.bn mid).2
  have mem:x∈exceptionalGrid64 D:=Finset.mem_map.mpr ⟨i,cond,atNode.symm⟩
  simp only[e8Credit64,if_pos mem,le_refl]
 | one i atNode one => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | zero i atNode zero => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | three i atNode three => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hv))
private theorem nodal72 (data:A.TerminalData B r) (x:L) (m:ℤ) {kind:TerminalSiteKind}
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

private theorem cutOrder72 (T₀:K[X]) (x:L) :
 0≤2*ord x (ext (planeMap T₀))-(if x∈terminalSupport (ext (planeMap T₀)) then (2:ℤ) else 0):=by
 rw[extended_polynomial_order]
 split
 ·rename_i root
  change x∈terminalSupport (ext (algebraMap K[X] E T₀)) at root
  rw[extend_algebraMap,terminalSupport,AlgEquiv.commutes,RatFunc.num_algebraMap,
   RatFunc.denom_algebraMap,roots_one] at root
  have pos:0<(T₀.map jK).rootMultiplicity x:=by
   rw[←Polynomial.count_roots]
   apply Multiset.count_pos.mpr
   rcases Finset.mem_union.mp root with p|p
   ·exact Multiset.mem_toFinset.mp p
   exact False.elim (Multiset.notMem_zero x (Multiset.mem_toFinset.mp p))
  omega
 omega
private theorem cutCore72 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:TSupport51 data cut pole T₀)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^6)) (dPow:B.den=e^(2^6))
  (hpower:EvenPowers47 data 6)
  : let x:=terminalCoordinates A B r
    let z:=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)
    Point39.CutWitness72 (min ((2^6:ℕ):ℤ) 2048) cut.natDegree pole.natDegree
      (rebate49 D cut pole) T₀.natDegree (x 14) ((x 18-x 19)/2) (x 10)
      (uDegree x) (yDegree x) (x 4+x 5) (x 5) (x 6) (x 8-z) (x 20)
        (2*((T₀.natDegree:ℚ) - (terminalSupport (ext (planeMap T₀))).card)):=by
 have level:4≤(6:ℕ):=by decide
 dsimp only[uDegree,yDegree]
 let H:=((2^6:ℕ):ℤ)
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
 have num43:2^6*J.natDegree=524288+B.den.natDegree:=by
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
 have charge:=second_ratio_even_root_cap_tight A B 6 J e Jn en df gPow dPow sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=wall1_global_degrees data input.bn input.qn input.q2 input.width
 obtain ⟨mn,dz,dy,dc⟩:=sourceParts53 A B input.bn input.width 6 J e gPow dPow sites
 have caps:=B6444Jet.joint53 A B 6 J e Jn en gPow dPow num43 sites
 have extraFlat71:=B6444Jet.charge32x71
   (fun f h y=>B6444Jet.Flat71.flatJoint71 (algebraMap BF64 _) f h y)
   A B 6 J e Jn en df gPow dPow num43 sites
 let U:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have later (P:ℤ) (d':Point39.Line53) (lev:Point39.Level53 P H)
   (eligible:Point39.Eligible53 .even P d') (x:L) (_:x∈sites):
   0≤d'.val (ord x k-2*ord x db-ord x dt) (2*ord x d+ord x y-ord x db-ord x dt-ord x ds)
    (ord x y) (ord x g-ord x rv+ord x db-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dt) (ord x g)
    (terminalDerivativeCharge 6 J x) (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x)
    (refund49 D cut pole x:ℤ) (2*ord x ds) 0 0 0 0 (if 0<ord x g then ord x y else 0):=by
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=terminal_power_order 6 J Jn x
  have hz:=terminal_power_order 6 e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:terminalDerivativeCharge 6 J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change terminalDerivativeCharge 6 J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^6:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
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
  obtain ⟨hh,h16,_,_⟩:=H_properties 6 level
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
   hh h16 hGdiv hc km dz' lev good (nodal72 data x m atSite pr)
  simp only[Point39.Line53.atSite,Point39.Line53.val,dz',zero_mul] at val ⊢
  exact val
 have sharp:=B6444Jet.jointCut72 A B J e Jn en gPow dPow num43 sites
 have count:(∑ x∈sites,e8Credit64 D x:ℤ)≤((narrowSites65 D).card:ℤ):=by
  have q:=creditSum64 (A:=A) (B:=B) (r:=r) sites
  change _ ≤ ((narrowSites65 D).card:ℚ) at q
  exact_mod_cast q
 have fsum:(∑ x∈sites,if x∈terminalSupport ds then (2:ℤ) else 0) = 2*((terminalSupport ds).card:ℤ):=by
  rw[← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sds,Finset.sum_const,
   nsmul_eq_mul,mul_comm]
 have laterCut (P:ℤ) (d':Point39.Line53) (lev:Point39.Level53 P H)
   (eligible:Point39.EligibleCut72 P d') (x:L) (_:x∈sites):
   0≤d'.val (ord x k-2*ord x db-ord x dt) (2*ord x d+ord x y-ord x db-ord x dt-ord x ds)
    (ord x y) (ord x g-ord x rv+ord x db-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dt) (ord x g)
    (terminalDerivativeCharge 6 J x) (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x)
    (refund49 D cut pole x:ℤ) (2*ord x ds) 0 0 (e8Credit64 D x)
    (2*ord x ds-(if x∈terminalSupport ds then (2:ℤ) else 0)) (if 0<ord x g then ord x y else 0):=by
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=terminal_power_order 6 J Jn x
  have hz:=terminal_power_order 6 e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:terminalDerivativeCharge 6 J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change terminalDerivativeCharge 6 J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^6:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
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
  obtain ⟨hh,h16,_,_⟩:=H_properties 6 level
  have one:=one_le_allowance (D:=D) x
  rw[ai] at one
  have one0:0≤orderOneCredit D x:=by unfold orderOneCredit;split<;>decide
  have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.cap input.primitive x
  rw[ai,av] at hs
  have direct:=data.direct53 input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite cut pole pr
  have ticket:=data.ticket53 input.p2 input.q2 input.r2 cut pole x atSite pr input.bn input.qn direct
  obtain ⟨_,_,_,_,_,dz',_,good⟩:=eligible
  have nmin:0≤e8Credit64 D x:=by unfold e8Credit64;split<;>decide
  have tmin:=cutOrder72 T₀ x
  have tp:2*ord x ds-2≤2*ord x ds-(if x∈terminalSupport ds then (2:ℤ) else 0):=by
   split<;>omega
  have credit:=sourceCredit64 data input x
  rw[ai,av] at credit
  have val:=(moved x m kind atSite pr).evenCut72 pr one0 one bcz hs (Int.natCast_nonneg _) ticket
   hh h16 hGdiv hc km dz' lev good (nodal72 data x m atSite pr) nmin tmin tp credit
  simp only[Point39.Line53.atSite,Point39.Line53.val,dz',zero_mul] at val ⊢
  exact val
 have claim:=Point39.aggregateCut72 (F:=2*((T₀.natDegree:ℤ)-((terminalSupport ds).card:ℤ))) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=((D.gj 2).natDegree:ℤ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ))
  (S:=0) (x:=0) («L»:=0) caps extraFlat71 (by positivity) mn charge (by simp;positivity) dz dy dc
  (dvd_zero _) hk low bd (Or.inr rfl) count sharp (by simp[Point39.Fee53]) (by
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
   exact total) (by
   intro P d' lev eligible
   have total:=Finset.sum_nonneg (laterCut P d' lev eligible)
   have zero:=eligible.2.2.2.2.2.1
   simp only[Point39.Line53.val,zero,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree g sites sg,terminal_sum_degree rv sites sr,terminal_sum_degree k sites sk,
    terminal_sum_degree d sites sd,terminal_sum_degree y sites sy,sum_three_credit D input.cap sites sv,
    sum_one_credit D sites sb,osum,asum,terminal_sum_degree db sites sdb,terminal_sum_degree dt sites sdt,
    terminal_sum_degree ds sites sds,dgdb,dgdt,dgds,Finset.sum_const_zero] at total ⊢
   rw[hg,hy,hr,hd,fsum,←mul_sub] at total
   exact total)
 unfold U at claim
 push_cast at claim
 rw[denominator_coordinate (A:=A) (B:=B) (r:=r),
  source_coordinate (A:=A) (B:=B) (r:=r),
  u_coordinate (A:=A) (B:=B) (r:=r)] at claim
 simp only[terminalCoordinates] at claim ⊢
 push_cast
 exact claim

theorem witness {x:ℕ→ℚ} {z db dt back δ τ:ℚ}
  (h:EvenSource72 x z db dt back δ τ):
  Point39.CutWitness72 64 db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
   (uDegree x) (yDegree x) (x 4+x 5) (x 5) (x 6) (x 8-z) (x 20) (2*τ):=by
 cases h with
 | intro data input cut pole T₀ cn pn tn moved J e Jn en df gPow dPow hp =>
  exact cutCore72 data input cut pole T₀ cn pn tn moved J e Jn en df gPow dPow hp
theorem nonneg {x:ℕ→ℚ} {z db dt back δ τ:ℚ}
  (h:EvenSource72 x z db dt back δ τ):0≤x 20:=by
 cases h
 simp only [terminalCoordinates]
 positivity
end Cut72
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
