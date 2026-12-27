import ProximityPrize.SubmissionBinaryLower.Net4964BigK0
import ProximityPrize.SubmissionBinaryLower.Res53
import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem charge4 {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H≤G):4*H≤c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4≤m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4≤m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem bucket15 {H b t:ℤ} (hH:16≤H) (ht:H*b=4*t)
  (le:4*t≤15*H):4*t≤14*H∨4*t=15*H:=by
 by_cases hb:b≤14
 ·left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
theorem TPoint47.price51 {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
  (raw:TPoint47 d kind n B m) (pr:TerminalPointRows kind n):MoveCharge51 0 (2*d) d kind n:=by
 intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp
 intro H r₀ w₀ δ v G K₀ e hGdiv hzdiv hc hb₀ hL hL0 hh hh0 hh4 hh1 fresh hnear cash cn cn1 boost
 let r:=r₀-3*d+d%2
 let w:=w₀-d+d%2
 let K:=K₀-2*d
 let a:=n.leading-4*d+2*(d%2)
 have sh:=raw.normalize pr
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  linarith only[hb₀]
 let ρ:=cash+4*(d-d%2)+16*d
 have n0:0≤ρ:=by have:=raw.pos;unfold ρ;omega
 have n1:8*K-4*w-34-31*δ≤ρ:=by
  unfold ρ K w
  have:=raw.pos
  omega
 have paid:Reserve51 K r w a v δ (d%2) ρ:=by
  have h:=raw.pos
  refine ⟨n0,n1,?_,?_,?_⟩
  ·unfold ρ K w r
   unfold boost51 at boost
   split_ifs at boost<;>omega
  ·intro hi
   unfold ρ K w r
   unfold K w at hi
   unfold boost51 at boost
   split_ifs at boost<;>omega
  by_cases off:d%2=0
  ·exact Or.inl off
  have aa:=raw.a
  have bb:=raw.b
  have cc:=raw.det
  have fb:=pr.first_factor
  have fs:=pr.first_source_simple
  have sc:=pr.second_factor
  have de:=pr.D_eq
  have cr:=pr.cross_polynomial_nonneg
  have rr:n.firstCoefficient≤r₀:=by unfold r₀;omega
  unfold a r K
  change _≤K₀+δ at cc
  change _≤n.middle+δ at bb
  omega
 suffices hh:(P.B-P.C-4*Q)*(d%2)≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*ρ by
  unfold Weight.score K r w ρ at hh
  unfold Weight.score
  linarith only[hh]
 let spec:=gSpec45
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 have ⟨hr0,hK,hs⟩:=sh.basic pr.second_numerator_nonneg
 have he:e=0∨e=1:=pr.second_source_simple
 have hi:δ=0∨δ=1:=sh.low
 have hi':0≤δ:=by omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H≤H*h:=by nlinarith only[hH,hh]
 have v1:v=1→False:=by omega
 have q:Point6435 K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear * - he;omega,hi',by clear * - v0 hi;omega,hr0,sh.lead,hK,hs,
   fun h=> (v1 h).elim,fun _=> by have par:=sh.parity;clear * - par he hr0;omega,sh.parity⟩
 have so':4*v-3*δ+bc≤2*K-w:=raw.so pr bc bci bcz
 rcases hGcase with h0|hg
 ·obtain ⟨hw,gap,hn⟩:=sh.atZero h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zero45 (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp mod16 hw gap hn (fun h=> (v1 h).elim) zz (d%2) ρ paid
 have gp:0<G:=by clear * - hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg;omega
 have mg:1≤ G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=charge37 hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have ve44:v=1→e=1:=fun h=> (v1 h).elim
 have far:w≤ r→(2*G-δ≤ r∨2*G+a≤ w+r) →
   (P.B-P.C-4*Q)*(d%2)≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e+Q*ρ:=by
  intro hw ca
  have py:=far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh (by clear * - hH hm;omega) hw ca py
   (far45 hH (by linarith only[hb,zz]) mg fresh) (d%2) ρ paid
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨h2g,hw⟩:=sh.atFar gp hcG
  exact far hw (Or.inl h2g)
 have hLs:=(wall1_caseB_lt pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear
  obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w≤2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.atNear gp (lt_of_not_ge hcG) hkw
  have hwit:4*(a+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,pr.first_denominator_nonneg,sh.pay,hMin]
  have hhL:0≤Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH;omega,by clear * - hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (gInfo45 mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4
  exact val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=> (v1 h).elim⟩ hhL hhX nw (d%2) ρ paid
 by_cases hw:w≤r
 ·exact far hw (Or.inr (by clear * - hLf;omega))
 obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w≤2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi;omega
  have tm:=costMainMult37 hH ht hL0 hh4
  have bt:0≤b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
  have lp:=gInfo45 mg bt (by omega) fresh
  rw[min_eq_left bt] at lp
  have m2:2*H≤ G→spec.rest*H≤H*τ:=by
   intro mg
   have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H≤c:=by
   have m0:(G/H)%2≤1:=by clear * - hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,charge4 hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=> tm.1)
   (fun _=> tm.2.imp (fun le=> ⟨le,bucket15 hH ht le⟩) id)
   (fun hq=> mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_ (d%2) ρ paid
  intro hq seven
  have bg:7≤ b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[←b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8≤ b by omega])
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
def TMove51 (db dt d:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop:=
 (db=0∧dt=0∧d=0)∨(dt=n.leading∧d=0∧MoveRaw47 db kind n) ∨
  (db=0∧dt=2*d∧∃B m:ℤ,TPoint47 d kind n B m)
theorem TMove51.old {db dt d:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (a:TMove51 db dt d kind n):MoveAt48 db dt kind n:=by
 rcases a with ⟨h,j,_⟩|⟨h,_,j⟩|⟨h,j,B,m,q⟩
 ·exact .inl ⟨h,j⟩
 ·exact .inr (.inl ⟨h,j⟩)
 ·exact .inr (.inr ⟨h,d,B,m,j,q⟩)
theorem TMove51.charge {db dt d:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (a:TMove51 db dt d kind n) (pr:TerminalPointRows kind n):MoveCharge51 db dt d kind n:=by
 rcases a with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,q⟩|⟨rfl,rfl,B,m,q⟩
 ·exact MoveCharge51.free pr
 ·exact q.charge51 pr
 ·exact q.price51 pr
def TSupport51 (data:A.TerminalData B r) (cut pole T₀:K[X]):Prop:=
 ∀ (x:L) (m:ℤ) (kind:TerminalSiteKind),TerminalSiteAt D x kind →
  TerminalPointRows kind (data.pointNumbers x m) →
  TMove51 (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) (ord x (ext (planeMap T₀)))
   kind (data.pointNumbers x m)
theorem TSupport51.old {data:A.TerminalData B r} {cut pole T₀:K[X]}
  (h:TSupport51 data cut pole T₀):ChargeSupport47 data cut pole:=
 fun x m kind site pr => (h x m kind site pr).old
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
inductive Mode53 where
 | g | f | p | a | even
 deriving DecidableEq
def Mode53.spec:Mode53 → Spec
 | .g => gSpec45
 | .f => pSpec45
 | .p => ⟨-6,1,0,-2,-3,-4,1,6,-6,-6,-6,-3,-2,0,0,-6,-2,false,6,2⟩
 | .a => ⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,7,2⟩
 | .even => gSpec45
def Mode53.zero (m:Mode53) (H t z L xT yT:ℤ):Prop :=
 match m with
 | .g => Zero45 H t L xT yT
 | .f => ZeroP45 H t L xT yT
 | .even => t=0∨H≤2*t∨2*t≤ -H
 | _ => Zero m.spec H t z L xT yT
def Mode53.far (m:Mode53) (H t G a k r w i xT yT:ℤ):Prop :=
 match m with
 | .g => Far45 H t yT∧(G=H → 4*t=H → 0≤xT)∧(t<0 → a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w)
 | .f => FarP45 H t yT∧(t<0 → a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w)
 | _ => m.spec.low*H+m.spec.penalty*min 0 (4*t)≤yT
def Mode53.main (m:Mode53) (H t G L xT yT:ℤ): Prop :=
 (2*H≤G → m.spec.rest*H≤ yT) ∧
 (G=2*H → 4*t≤9*H∨(4*t=10*H∧0≤L)∨11*H≤4*t) ∧
 (G=3*H → 4*t≤15*H∨(4*t=16*H∧0≤L ∧ -H≤xT)∨17*H≤4*t) ∧
 (G=H → Main m.spec H t L xT yT) ∧
 (G=H → 7*H≤4*t → (4*t=7*H ∧ -(match m with | .g=>8 | .f=>9 | _=>6)*H≤yT)∨8*H≤4*t)
structure Line53 where
 n:ℤ
 b:ℤ
 v:ℤ
 k:ℤ
 r:ℤ
 e:ℤ
 w:ℤ
 a:ℤ
 c:ℤ
 j:ℤ
 p:ℤ
 t:ℤ
 g:ℤ
 z:ℤ
 l:ℤ
 x:ℤ
 s:ℤ
def Line53.val (d:Line53) (k r e w a G c b v i p T z L xT yT j:ℤ):ℤ :=
 d.n*(i-b)+d.b*b+d.v*v+d.k*k+d.r*r+d.e*e+d.w*w+d.a*a+d.c*c+d.j*j+d.p*p+d.t*T+
 d.g*G+d.z*z+d.l*L+d.x*xT+d.s*yT
def Line53.price (d:Line53) (k r e w a G c b v i p T u z L xT yT j:ℤ):ℤ :=
 d.val k (r-u) e (w-u) (a-a%2+2*T-2*u) G c b v i p T z L xT yT j
def Level53 (P H:ℤ):Prop:=if P=2048 then P≤H else H=P
structure Frame53 (k r e w a H G c b v i p T u z L xT:ℤ):Prop where
 q:Point6435 k r w e v i a H G c L xT
 b0:0≤b
 bi:b≤ i
 so:4*v-3*i+b≤2*k-w
 cz:0≤z
 hg:H∣G
 hc:c=G-H*((G/H)%2)
 hd:16∣H
 pay:Reserve53 k r w e v i a G p T u
 limit:a≤2*r+i+1
theorem Frame53.oddLimit {k r e w a H G c b v i p T u z L xT:ℤ}
 (h:Frame53 k r e w a H G c b v i p T u z L xT):a-a%2≤2*r+2*i:=by
 have :=h.limit
 have :=h.q.hi
 omega
structure Zero53 (k r e w v i:ℤ):Prop where
 src:i=1 → e=0
 hw:w≤r+i
 gap:e=1 → w<r
 neg:w<0 → -w≤k
 hv:v=1 → e=0∧2≤r∧w≤0∧(w<0 → 1-w≤k)
structure High53 (k r e w a H G b v i:ℤ):Prop where
 hi:H≤G
 src:i+v≤e
 hw:r<w
 eq:w=2*G+a-r
 w2:w≤2*r+i-4*v
 w5:5*w≤4*G+4*r-2*e+5*i+2
structure Rules53 (m:Mode53) (P:ℤ) (d:Line53):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  Zero53 k r e w v i → m.zero H (k-r+w) z L xT yT →
  0≤d.price k r e w a 0 c b v i p T u z L xT yT 0
 far:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  m.far H (k-r+w) G a k r w i xT yT →
  0≤d.price k r e w a G c b v i p T u z L xT yT e
 near:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near m.spec G H a r w i L xT yT → 0≤d.price k r e w a G c b v i p T u z L xT yT e
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → m.main H (k-r+w) G L xT yT →
  0≤d.price k r e w a G c b v i p T u z L xT yT e
structure EvenHigh66 (k r e w a H G b v i T:ℤ) : Prop extends High53 k r e w a H G b v i where
 edge:i=0 → e=0 → T=0 → 4*G+4*r<5*w → a%4=0
theorem EvenHigh66.step66 {k r e w a H G b v i T:ℤ}
 (h:EvenHigh66 k r e w a H G b v i T) (z:ℤ) (hi:0≤ i) (he:0≤e) (ht:0≤T):
 5*w≤4*G+4*r+7*i+2*T ∨ a≤4*z ∨ 4*z+4≤a:=by
 have bound:=h.w5
 by_cases b0:4*G+4*r+7*i+2*T<5*w
 ·have z0:=h.edge (by omega) (by omega) (by omega) (by omega)
  omega
 omega
structure EvenRules53 (P:ℤ) (d:Line53):Prop where
 zero:∀ {k r e w a H c b v i p T u:ℤ},
  Frame53 k r e w a H 0 c b v i p T u 0 0 0 → Level53 P H → H∣2*(k-r+w) →
  Zero53 k r e w v i → Mode53.even.zero H (k-r+w) 0 0 0 0 →
  0≤d.price k r e w a 0 c b v i p T u 0 0 0 0 0
 small:∀ {k r e w a H G c b v i p T u:ℤ},
  Frame53 k r e w a H G c b v i p T u 0 0 0 → Level53 P H → H∣2*(k-r+w) →
  H≤G → i+v≤e → w≤r+i → 0≤d.price k r e w a G c b v i p T u 0 0 0 0 e
 main:∀ {k r e w a H G c b v i p T u:ℤ},
  Frame53 k r e w a H G c b v i p T u 0 0 0 → Level53 P H → H∣2*(k-r+w) →
  EvenHigh66 k r e w a H G b v i T → 0≤d.price k r e w a G c b v i p T u 0 0 0 0 e
end
section
set_option maxHeartbeats 1700000
section
set_option maxRecDepth 5200
namespace Frame53
variable {k r e w a H G c b v i p T u z L xT:ℤ}
theorem basics (h:Frame53 k r e w a H G c b v i p T u z L xT):
  e≤r∧0≤u∧u≤1∧2*u≤T∧v+u≤1∧v+3*u≤a∧u≤k+i∧2*u≤r+i ∧
  e+u≤r+i∧0≤a-a%2∧a-a%2≤a∧a≤1+(a-a%2)∧G-H≤c ∧
  5*(8*k-4*w-34-31*i)-40*r≤3*(p+8*T+4*u):=by
 have hh:=h.q.hH
 have gi:G-H≤c:=by
  have m0:(G/H)%2≤1:=by omega
  nlinarith only[h.hc,hh,m0]
 have he:=h.q.he
 have hr:=h.q.hr
 have hv:=h.q.hv
 have ha:=h.q.ha
 have hi:=h.q.hi
 have hk:=h.q.hK
 have hp:=h.q.hp
 have va:v≤a:=by
  by_cases y:v=1
  ·have :=(h.q.hv1 y).1;omega
  omega
 obtain ⟨n,_,vz,dis,t1,_⟩:=h.pay.pole
 have uv:v+u≤1:=by
  rcases dis with z|⟨z,_⟩
  ·omega
  have :=vz (by omega)
  omega
 have paid:=h.pay.pos
 have big:=h.pay.large
 clear * - gi he hr hv ha hi hk hp va n dis t1 uv paid big
 refine ⟨by omega,by omega,by omega,by omega,uv,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,gi,?_⟩
 by_cases y:0<8*k-4*w-34-31*i
 ·have :=big y;omega
 omega
theorem modT (h:Frame53 k r e w a H G c b v i p T u z L xT):(T-2*u)%4=0:=by
 obtain ⟨_,_,_,d,h1,h0⟩:=h.pay.pole
 omega
theorem fix (h:Frame53 k r e w a H G c b v i p T u z L xT):
  T≤0∨(2≤T∧v≤0∧5*(8*k-4*w+a+e)-18*T+10*u≤p) :=by
 obtain ⟨_,even,v0,_⟩:=h.pay.pole
 by_cases z:0<T
 ·exact .inr ⟨by omega,(v0 z).le,h.pay.fixed z⟩
 exact .inl (by omega)
theorem large (h:Frame53 k r e w a H G c b v i p T u z L xT) (hr:2≤r) :
  5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by
 by_cases x:0<8*k-4*w-34-31*i
 ·exact h.pay.large x
 have pos:=h.pay.pos
 obtain ⟨tn,_,_,dis,_⟩:=h.pay.pole
 omega
theorem bucket (h:Frame53 k r e w a H G c b v i p T u z L xT) (hg:H≤G):
  G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤G∧4*H≤c) :=by
 have hh:=h.q.hH
 rcases charge37 hh h.hg h.hc hg with h1|h2|h3|⟨h4,_⟩
 ·exact .inl h1
 ·exact .inr (.inl h2)
 ·exact .inr (.inr (.inl h3))
 refine .inr (.inr (.inr ⟨h4,?_⟩))
 have hc:=h.hc
 obtain ⟨m,eq⟩:=h.hg
 rw[eq,Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4≤m:=by by_contra! t; nlinarith only[t,h4,hh,eq]
 have mm:4≤m-m%2:=by omega
 nlinarith only[mm,hh,hc]
theorem noG (h:Frame53 k r e w a H 0 c b v i p T u z L xT) (q:Zero53 k r e w v i):
  e+i+v≤1∧e+2*v+2*u≤r∧e+2*v≤r-w+i∧2*v≤k+i∧0≤k+w+i∧2*w-2*i≤a∧a≤2*r+1+i:=by
 obtain ⟨_,rw,vk,vw⟩:=numZero50 h.q q.hw q.gap q.neg q.hv
 have he:=h.q.he
 have hr:=h.q.hr
 have hi:=h.q.hi
 have hv:=h.q.hv
 have hp:=h.q.hp
 have src:=q.src
 have vv:=q.hv
 obtain ⟨_,_,_,_,uv,_,_,ru,_⟩:=h.basics
 have pole:=h.pay.pole.2.2.2.1
 refine ⟨?_,?_,by omega,by omega,by omega,h.pay.tight rfl⟩
 all_goals
  by_cases hv0:v=1
  ·have :=vv hv0;omega
  by_cases hi0:i=1
  ·have :=src hi0;omega
  omega
theorem noGPay (h:Frame53 k r e w a H 0 c b v i p T u z L xT):
  8*k-4*w+a+e≤34+31*i-1 ∨
  (2≤T∧5*(8*k-4*w+a+e)-18*T+10*u≤p) ∨
  5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by
 by_cases lo:0≤8*k-4*w-34-31*i+a+e
 ·rcases h.fix with t|⟨t,_,g⟩
  ·exact .inr (.inr (h.pay.zero rfl (le_antisymm t h.pay.pole.1) lo))
  exact .inr (.inl ⟨t,g⟩)
 omega
theorem outside (h:Frame53 k r e w a H G c b v i p T u z L xT)
  (hg:H≤G) (hw:w≤r) (hc:2*G-i≤r∨2*G+a≤w+r):
  e≤2*k-w+4*i-4*v-b+r-w∧G≤r∧H+e≤r ∧
  5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u) :=by
 obtain ⟨_,co,rg,re⟩:=numFar50 h.q h.b0 h.bi h.so h.hd hg hw hc
 exact ⟨co,rg,re,h.large (by have :=h.q.hH;omega)⟩
theorem peak (h:Frame53 k r e w a H G c b v i p T u z L xT) (q:High53 k r e w a H G b v i):
  2*(3*r-2*G)≥3*(a-i)+e∧e+b≤(2*k-w+3*i-4*v-b)+a+i ∧
  5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u) :=by
 have hv:=h.q.hv
 have hi:=h.q.hi
 have he:=h.q.he
 have src:=q.src
 obtain ⟨_,_,_,_,t1,t2,_⟩:=numMain50 h.q h.b0 h.bi h.so (by omega) (by omega) q.eq q.w2 q.w5 _ _ rfl rfl
 have rc:2≤r:=by have :=q.hi;have :=h.q.hH;have :=q.eq;have :=q.w2;have :=h.q.ha;omega
 exact ⟨t1,t2,h.large rc⟩
end Frame53
theorem evenDelta53 {H s:ℤ} (hp:16≤H) (hd:H∣2*s):
  4*s≤4*H∨4*s=6*H∨8*H≤4*s:=by
 obtain ⟨m,hm⟩:=hd
 rcases (show m≤2∨m=3∨4≤m by omega) with l|e|g
 ·left;nlinarith only[l,hp,hm]
 ·right;left;rw[e] at hm;omega
 right;right;nlinarith only[g,hp,hm]
end
section
set_option maxRecDepth 6400
theorem splitMultiple53 {t d:ℤ} (div:d∣t) (hd:0<d) (b:ℤ) :
  t≤d*b∨d*(b+1)≤t:=by
 obtain ⟨j,rfl⟩:=div
 rcases le_or_gt j b with h|h
 ·exact .inl (mul_le_mul_of_nonneg_left h hd.le)
 exact .inr (mul_le_mul_of_nonneg_left (by omega) hd.le)
theorem step53 (t n:ℤ):t≤n∨n+1≤t:=by omega
theorem splitGap53 {t d:ℤ} (div:t%d=0) (hd:0<d) (b:ℤ) :
  t≤d*b∨d*(b+1)≤t:=splitMultiple53 (Int.dvd_of_emod_eq_zero div) hd b
theorem nearDiv53 {G H L M:ℤ} (h:4*G-H<M → 4*G≤L∧4*G≤M) :
  M≤4*G-H∨(4*G≤L∧4*G≤M):=by
 rcases le_or_gt M (4*G-H) with t|t
 ·exact .inl t
 exact .inr (h t)
theorem costs53 {t H L d e y:ℤ} (hy:d*H+e*min 0 (4*t)≤y)
  (hb:4*t≤H∨(4*t=2*H∧0≤L)∨3*H≤4*t):
  (4*t≤0∧d*H+e*(4*t)≤y)∨(0≤4*t∧4*t≤H∧d*H≤y) ∨
  (4*t=2*H∧0≤L∧d*H≤y)∨(3*H≤4*t∧d*H≤y):=by
 rcases le_total (4*t) 0 with a|a
 ·rw[min_eq_right a] at hy
  exact .inl ⟨a,hy⟩
 rw[min_eq_left a,mul_zero,add_zero] at hy
 omega
namespace Frame53
variable {k r e w a H G c b v i p T u z L xT:ℤ}
theorem far1 (h:Frame53 k r e w a H G c b v i p T u z L xT) (hg:H≤G)
  (ax:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w)) (eq:4*(k-r+w)=H) :
  0≤xT∨2*H≤G:=by
 have :=h.q.hH
 rcases h.bucket hg with h|h|h|h
 ·exact .inl (ax.1 h eq)
 all_goals right;omega
theorem vCases (h:Frame53 k r e w a H G c b v i p T u z L xT):
  v≤0∨(v=1∧a=1∧1≤r∧4≤2*k-w∧T≤0∧u≤0):=by
 have hv:=h.q.hv
 have hi:=h.q.hi
 have pay:=h.pay.pole
 by_cases vv:v=1
 ·have t:=h.q.hv1 vv
  have nz:=pay.2.2.1
  have nt:T≤0:=by by_contra! y;have:=nz y;omega
  have hu:=pay.2.2.2
  right
  omega
 omega
theorem uCases (h:Frame53 k r e w a H G c b v i p T u z L xT):
  u≤0∨(1≤u∧2≤T∧3≤a∧2≤r+i∧1≤k+i):=by
 have pay:=h.pay.pole
 omega
theorem step (h:Frame53 k r e w a H G c b v i p T u z L xT) (hg:H≤G):
  G=H∨2*H≤G:=by
 have :=h.q.hH
 have :=h.bucket hg
 omega
end Frame53
end
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem siteE32x0x60:EvenRules53 32 ⟨3043779282,1552694167,-4572197481,1390858616,1034454662,-992803314,-1374491190,170018314,323669303,657364105,0,50000000000,100,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
   ·rcases step53 e 0 with s1|s1
    ·rcases step53 w (0) with s2|s2
     ·linarith only[lev,F,h.q.hr,re,I,A,yn,B,ezr,erz,s0,s2]
     ·linarith only[lev,F,h.q.hv.1,re,I,A,ut,yn,B,ez,t,s1,s2]
    ·linarith only[lev,F,re,I,A,ut,yn,ay,B,ez,erz,az,t,s1]
   ·obtain ⟨s06,s07,s08,_⟩:=hz.hv s0
    linarith only[lev,F,D,I,A,yn,B,ez,ezr,erz,s02,s03,s07]
  ·linarith only[lev,F,D,h.q.hr,re,I,A,ut,yn,ay,B,erz,az,t]
  ·linarith only[lev,F,D,h.q.hr,re,I,A,yn,ay,B,ezr,erz,az,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.hc
  have F:=h.bi
  have I:=h.so
  have J:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·rcases step53 w (-1) with s1|s1
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-1) with s2|s2
    ·linarith only[lev,J,F,B,I,A,un,ue,yn,D,hg,h.oddLimit,s0,s2]
    ·linarith only[lev,J,F,B,I,A,un,ue,yn,D,hg,ie,s1,s2]
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·rcases step53 w (0) with s3|s3
     ·linarith only[lev,F,B,re,I,A,ut,yn,D,hg,ie,s0,s2,s3]
     ·rcases step53 i 0 with s4|s4
      ·linarith only[lev,F,B,re,I,A,ut,yn,D,hg,ie,s0,s2,s4]
      ·rcases step53 w (1) with s5|s5
       ·linarith only[lev,F,re,I,A,ut,yn,D,hg,ie,s0,s2,s4,s5]
       ·linarith only[lev,F,B,re,I,A,ut,yn,D,hg,ie,s0,s2,s5]
    ·have s26:1≤e:=by have:=J;omega
     rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
     ·linarith only[lev,F,B,h.q.he.2,I,A,ut,yn,D,hg,s0,s1,s23,s3]
     ·linarith only[lev,F,B,re,I,A,ue,yn,D,hg,ie,s0,s1,s3]
  ·linarith only[lev,J,F,B,h.q.he.2,I,A,un,ue,yn,D,hg,hw,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.bi
  have F:=h.so
  have I:=h.q.he.2
  have J:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·rcases splitGap53 h.q.hp (by decide) (12) with s1|s1
   ·linarith only[lev,h.q.hv.1,B,I,F,A,ut,yn,ay,J,hg,high.eq,la,s0,s1]
   ·linarith only[lev,h.q.hi,D,F,A,un,uv,ay,J,hg,ie,high.w2,la,s0,s1]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
     ·rcases splitGap53 h.q.hp (by decide) (10) with s4|s4
      ·linarith only[lev,D,B,I,A,ut,yn,cm,high.eq,high.w2,high.w5,lm,s0,s1,s4]
      ·linarith only[lev,D,A,ut,ay,cm,ie,high.eq,high.w5,lm,s0,s1,s2,s3,s4]
     ·linarith only[lev,D,B,A,ut,ya,cm,ie,high.w2,high.w5,lm,s0,s1,s2,s3]
    ·have s26:1≤e:=by have:=h.q.hi;omega
     linarith only[lev,D,B,I,A,ut,ay,cm,high.eq,high.w2,high.w5,s0,s1,s2,s21]
   ·linarith only[lev,D,B,F,A,ut,ay,J,ie,high.w2,high.w5,lm,la,s0,s11]
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (8) with s2|s2
    ·rcases splitGap53 h.q.hp (by decide) (31) with s3|s3
     ·linarith only[lev,D,B,I,F,A,ut,ay,high.w2,high.w5,lm,la,s1,s11,s3]
     ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
       ·rcases step53 e 0 with s6|s6
        ·linarith only[lev,D,F,A,ut,yn,ay,ie,high.eq,high.w2,lm,s11,s2,s3,s6]
        ·linarith only[lev,D,F,A,ut,ay,ie,high.eq,high.w2,la,s11,s2,s3,s4,s6]
       ·linarith only[lev,D,B,F,A,ut,ie,high.w2,high.w5,s11,s2,s3,s4,s5]
      ·have s46:1≤e:=by have:=h.q.hi;omega
       linarith only[lev,D,B,F,A,ut,ay,high.eq,high.w2,high.w5,la,s11,s3,s41,s43]
    ·linarith only[lev,D,B,F,A,ut,ay,cm,ie,high.w2,high.w5,lm,la,s11,s2]
   ·linarith only[lev,D,B,F,A,ut,ay,J,cm,ie,high.w2,high.w5,lm,la,s11]
theorem siteE32x1x60:EvenRules53 32 ⟨49418186956,29640489420,-29692604089,15451326300,9270795820,-4918366499,-14215220104,0,3708318289,0,0,50000000000,100,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,t,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,ay,h.q.hc,erz,az,t,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,ay,h.q.hc,erz,az,t,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·linarith only[lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,un,ue,h.q.hc,hg,s0]
  ·linarith only[lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,un,ue,h.q.hc,hg,hw,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.bi
  have F:=h.q.he.1
  have I:=h.q.hv.1
  have J:=h.so
  have K:=h.q.hc
  have M:=h.q.hp
  have N:=h.q.hs
  have Q:=h.q.he.2
  have R:=h.q.hH
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=R;omega) (2) with s0|s0
  ·rcases splitGap53 M (by decide) (12) with s1|s1
   ·linarith only[lev,B,h.b0,I,Q,J,A,un,K,hg,high.eq,la,s0,s1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
    ·rcases step53 a (2) with s3|s3
     ·rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
      ·rcases step53 e 0 with s5|s5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
        ·rcases step53 a (0) with s7|s7
         ·rcases splitMultiple53 hb0 (by have:=R;omega) (1) with s8|s8
          ·linarith only[lev,B,D,N,J,A,un,K,high.w5,lm,la,s1,s7,s8]
          ·linarith only[lev,B,D,F,J,A,un,cm,ie,high.eq,s1,s4,s7,s8]
         ·rcases splitGap53 M (by decide) (13) with s8|s8
          ·linarith only[lev,D,I,J,A,un,K,hg,ie,high.eq,s0,s5,s7,s8]
          ·linarith only[lev,B,D,I,F,N,J,A,un,K,high.eq,s0,s3,s8]
        ·rcases splitGap53 M (by decide) (13) with s7|s7
         ·linarith only[lev,B,D,I,J,A,un,ya,K,hg,high.eq,s0,s5,s6,s7]
         ·linarith only[lev,B,D,I,F,N,J,A,un,K,high.eq,s0,s3,s7]
       ·rcases splitMultiple53 hb0 (by have:=R;omega) (1) with s6|s6
        ·linarith only[lev,B,D,N,J,A,un,K,high.w5,lm,la,s1,s3,s6]
        ·rcases h.vCases with s7|⟨s7,s71,s72,s73,s74,s75⟩
         ·linarith only[lev,B,D,J,A,un,cm,high.eq,s1,s3,s4,s5,s6,s7]
         ·have s76:1≤e:=by have:=B;omega
          linarith only[lev,B,D,J,A,un,K,high.w5,lm,la,s0,s1,s5,s73]
      ·linarith only[lev,B,D,N,J,A,un,yn,high.w5,lm,la,h.limit,h.oddLimit,s1,s41]
      ·linarith only[lev,B,D,F,N,J,A,un,high.w5,lm,la,s0,s4,s41]
      ·linarith only[lev,B,D,F,N,J,A,un,K,cm,high.w5,lm,la,s41]
     ·rcases splitGap53 M (by decide) (13) with s4|s4
      ·linarith only[lev,B,D,I,Q,J,A,un,K,hg,high.eq,s0,s3,s4]
      ·linarith only[lev,B,D,I,F,N,J,A,un,K,high.w5,s0,s4]
    ·rcases splitGap53 M (by decide) (13) with s3|s3
     ·linarith only[lev,B,D,I,Q,J,A,un,ya,K,hg,high.eq,s0,s2,s3]
     ·linarith only[lev,B,D,I,F,N,J,A,un,K,high.w5,s0,s3]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
     ·rcases splitGap53 M (by decide) (10) with s4|s4
      ·linarith only[lev,D,Q,J,A,un,cm,high.w2,high.w5,lm,la,s0,s1,s4]
      ·rcases splitGap53 M (by decide) (11) with s5|s5
       ·linarith only[lev,D,F,A,un,cm,ie,high.eq,high.w5,lm,s0,s1,s2,s5]
       ·linarith only[lev,B,D,F,A,un,ay,cm,high.eq,high.w5,s0,s1,s2,s3,s5]
     ·rcases step53 e 0 with s4|s4
      ·rcases splitGap53 M (by decide) (12) with s5|s5
       ·rcases splitGap53 M (by decide) (11) with s6|s6
        ·linarith only[lev,D,A,un,ya,cm,ie,high.w2,high.w5,lm,s0,s1,s2,s3,s6]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s7|s7
         ·linarith only[lev,B,D,F,A,un,ay,cm,high.eq,high.w5,s0,s1,s2,s6,s7]
         ·linarith only[lev,D,A,un,ya,cm,ie,high.eq,high.w5,s0,s1,s2,s4,s5,s7]
       ·rcases splitGap53 M (by decide) (22) with s6|s6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (20) with s7|s7
         ·rcases splitGap53 M (by decide) (13) with s8|s8
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with s9|s9
           ·rcases step53 a (8) with s10|s10
            ·linarith only[lev,B,D,A,un,cm,ie,high.eq,high.w5,s0,s1,s2,s5,s10]
            ·linarith only[lev,D,A,un,K,cm,ie,high.eq,high.w5,s0,s2,s4,s8,s10]
           ·linarith only[lev,D,A,un,ya,cm,ie,high.eq,high.w5,lm,s0,s1,s2,s8,s9]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with s9|s9
           ·rcases step53 a (12) with s10|s10
            ·linarith only[lev,B,D,A,un,cm,ie,high.eq,high.w5,s0,s1,s2,s8,s10]
            ·rcases splitGap53 M (by decide) (14) with s11|s11
             ·linarith only[lev,D,F,A,un,cm,ie,high.eq,high.w5,s0,s1,s2,s10,s11]
             ·linarith only[lev,D,F,J,A,un,cm,ie,high.w5,s0,s1,s2,s11]
           ·rcases splitGap53 M (by decide) (14) with s10|s10
            ·linarith only[lev,D,J,A,un,ya,cm,ie,high.eq,high.w5,s0,s1,s2,s9,s10]
            ·linarith only[lev,B,D,J,A,un,cm,ie,high.w5,s0,s1,s2,s10]
         ·linarith only[lev,B,D,N,J,A,un,ya,K,cm,high.w5,lm,s0,s4,s7]
        ·linarith only[lev,B,D,F,N,J,A,un,cm,high.w5,lm,la,s1,s6]
      ·linarith only[lev,D,A,un,ya,cm,ie,high.w2,high.w5,lm,s0,s1,s2,s3,s4]
    ·have s26:1≤e:=by have:=B;omega
     linarith only[lev,B,D,A,un,cm,high.eq,high.w2,high.w5,s0,s1,s2,s21,s26]
   ·linarith only[lev,B,D,N,J,A,un,yn,high.w5,lm,la,h.limit,h.oddLimit,s0,s11]
   ·rcases splitMultiple53 hb0 (by have:=R;omega) (8) with s2|s2
    ·rcases splitGap53 M (by decide) (31) with s3|s3
     ·linarith only[lev,B,D,I,Q,J,A,un,high.w5,lm,la,s1,s11,s3]
     ·linarith only[lev,B,D,I,J,A,un,high.eq,high.w5,lm,la,s11,s2,s3]
    ·linarith only[lev,B,D,I,F,J,A,un,cm,high.w5,lm,la,s11,s2]
   ·linarith only[lev,B,D,F,N,J,A,un,K,cm,high.w5,lm,la,s0,s11]
theorem siteE32x2x60:EvenRules53 32 ⟨3841928214,2115855192,-2345176817,1166506008,786092945,-990726757,-1115400716,246281655,278202680,0,0,50000000000,100,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,A,ut,yn,h.q.hc,erz,t]
  ·linarith only[lev,h.bi,h.q.hK,h.q.he.2,h.so,A,uk,ue,yn,ay,h.q.hc,erz,az,t]
  ·linarith only[lev,h.bi,h.q.hK,h.q.he.2,h.so,A,uk,ue,yn,ay,h.q.hc,erz,az,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hc
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·rcases step53 w (-1) with s1|s1
   ·linarith only[lev,F,I,B,J,A,un,ue,yn,D,hg,hw,s0,s1]
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·rcases step53 w (0) with s3|s3
     ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-1) with s4|s4
      ·linarith only[lev,F,I,B,h.q.hs,J,A,un,ue,yn,D,hg,hw,s4]
      ·linarith only[lev,F,I,B,J,A,un,ue,yn,D,hg,s2,s3,s4]
     ·rcases step53 i 0 with s4|s4
      ·rcases splitGap53 h.q.hp (by decide) (0) with s5|s5
       ·linarith only[lev,I,h.q.hv.1,B,J,A,ut,yn,D,hg,s0,s3,s4,s5]
       ·linarith only[lev,F,I,B,h.q.hs,J,A,ut,yn,D,hg,hw,s0,s5]
      ·linarith only[lev,I,h.q.hv.1,B,re,J,A,ut,yn,D,hg,hw,s0,s4]
    ·have s26:1≤e:=by have:=F;omega
     linarith only[lev,F,I,B,re,J,A,ue,yn,D,hg,hw,s0,s23]
  ·linarith only[lev,F,I,h.q.hv.2,B,J,A,un,ue,yn,D,hg,hw,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.bi
  have I:=h.q.hv.1
  have J:=h.so
  have K:=h.q.hc
  have M:=h.q.hp
  have N:=h.vCases
  have Q:=h.q.hH
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=Q;omega) (2) with s0|s0
  ·rcases splitGap53 M (by decide) (12) with s1|s1
   ·linarith only[lev,h.b0,I,D,J,A,ut,yn,ay,K,hg,high.eq,la,s0,s1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
    ·rcases step53 a (2) with s3|s3
     ·rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
      ·rcases step53 e 0 with s5|s5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
        ·rcases step53 a (0) with s7|s7
         ·linarith only[lev,B,F,I,J,A,ut,yn,cm,high.eq,la,s0,s1,s4,s7]
         ·rcases splitGap53 M (by decide) (13) with s8|s8
          ·linarith only[lev,B,F,I,J,A,ut,yn,K,hg,high.eq,s0,s5,s7,s8]
          ·linarith only[lev,B,F,I,J,A,ut,ay,K,high.eq,la,s0,s3,s5,s8]
        ·linarith only[lev,B,F,I,J,A,ut,ay,K,high.eq,la,s0,s1,s5,s6]
       ·rcases splitMultiple53 hb0 (by have:=Q;omega) (1) with s6|s6
        ·linarith only[lev,B,F,D,h.q.hs,A,ut,ay,K,high.w5,lm,la,s1,s3,s6]
        ·rcases N with s7|⟨s7,s71,s72,s73,s74,s75⟩
         ·linarith only[lev,B,F,J,A,ut,ay,cm,high.eq,s1,s3,s4,s5,s6,s7]
         ·have s76:1≤e:=by have:=B;omega
          linarith only[lev,B,F,J,A,ut,ay,K,high.w5,lm,la,s0,s1,s71,s73]
      ·linarith only[lev,B,F,D,A,ut,ue,ay,high.w5,lm,la,s0,s1,s3,s41]
      ·linarith only[lev,B,F,D,h.q.hs,A,ut,ay,high.w5,lm,la,s0,s3,s4,s41]
      ·linarith only[lev,B,F,D,A,ut,ue,ay,cm,high.w5,lm,la,s0,s1,s3,s41]
     ·rcases splitGap53 M (by decide) (13) with s4|s4
      ·linarith only[lev,B,F,I,D,J,A,ut,ay,K,hg,high.eq,s0,s3,s4]
      ·linarith only[lev,B,F,I,D,h.q.hs,J,A,ut,ay,K,high.eq,la,s0,s4]
    ·linarith only[lev,B,F,I,D,J,A,ut,ay,K,high.eq,la,s0,s1,s2]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases N with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
     ·rcases splitGap53 M (by decide) (10) with s4|s4
      ·linarith only[lev,F,h.q.hv.2,D,A,ut,yn,cm,high.eq,high.w2,high.w5,lm,s0,s1,s4]
      ·linarith only[lev,B,F,A,ut,yn,ay,cm,high.eq,high.w5,lm,s0,s1,s2,s4]
     ·linarith only[lev,F,h.q.hv.2,D,J,A,ut,cm,high.w2,high.w5,s0,s1,s2,s3]
    ·have s26:1≤e:=by have:=B;omega
     linarith only[lev,B,F,D,A,ut,ay,cm,high.eq,high.w2,high.w5,s0,s1,s2,s21]
   ·linarith only[lev,B,F,D,J,A,ut,uv,ue,ay,high.w5,lm,la,s0,s11]
   ·rcases splitMultiple53 hb0 (by have:=Q;omega) (8) with s2|s2
    ·rcases splitGap53 M (by decide) (31) with s3|s3
     ·linarith only[lev,B,F,D,A,ut,yn,ay,high.w2,high.w5,lm,la,s1,s11,s3]
     ·rcases N with s4|⟨s4,s41,s42,s43,s44,s45⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
       ·rcases step53 e 0 with s6|s6
        ·linarith only[lev,B,F,J,A,ut,yn,high.eq,high.w5,lm,la,s11,s2,s3,s6]
        ·rcases splitMultiple53 hb0 (by have:=Q;omega) (7) with s7|s7
         ·linarith only[lev,B,F,I,D,J,A,ut,ay,high.w5,lm,la,s11,s3,s7]
         ·linarith only[lev,B,F,J,A,ut,ay,cm,high.eq,s1,s3,s4,s5,s6,s7]
       ·linarith only[lev,B,F,I,D,J,A,ut,ya,high.eq,lm,s1,s11,s2,s5]
      ·have s46:1≤e:=by have:=B;omega
       linarith only[lev,B,F,A,ut,ay,high.eq,high.w2,high.w5,la,s11,s2,s3,s41,s43]
    ·linarith only[lev,B,F,D,J,A,ut,uv,ay,cm,high.w5,lm,la,s11,s2]
   ·linarith only[lev,B,F,D,J,A,ut,uv,ue,ay,cm,high.w5,lm,la,s11]
