import ProximityPrize.SubmissionBinaryLower.EvenMiddle52
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open B6407ExteriorNative
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
open B6430Wall1R B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
private theorem cancel53 {x:L} {a b v u:L[X]} {o:ℤ}
  (nz:a*v+b*u≠0) (le:((a*v+b*u).rootMultiplicity x:ℤ)≤o)
  (high:o+2≤b.rootMultiplicity x):v≠0∧(a.rootMultiplicity x:ℤ)+v.rootMultiplicity x≤o:= by
 let n:ℕ:=(o+1).toNat
 have small:¬ (X-C x)^n∣a*v+b*u:=by
  intro h
  have h':= (le_rootMultiplicity_iff nz).mpr h
  unfold n at h'
  omega
 have h:¬ (X-C x)^n∣a*v:=fun d=>small (dvd_add d (dvd_mul_of_dvd_left
  ((pow_dvd_pow _ (show n≤b.rootMultiplicity x by unfold n; omega)).trans (pow_rootMultiplicity_dvd b x)) _))
 have av:a*v≠0:=fun z=>h (by rw [z];exact dvd_zero _)
 have hv:v≠0:=right_ne_zero_of_mul av
 have bound:=mt (le_rootMultiplicity_iff av).mp h
 rw [rootMultiplicity_mul av] at bound
 unfold n at bound
 exact ⟨hv,by omega⟩
private theorem shift53 {s:FractionRing L[X]} {x:L} {c:K} {w:ℤ}
  (pos:0<w) (nz:s+ext (planeMap (C c))≠0)
  (le:ord x (s+ext (planeMap (C c)))≤ -w): s≠0∧ord x s≤ -w:=by
 by_cases h:ext (planeMap (C c))=0
 ·rw [h,add_zero] at nz le
  exact ⟨nz,le⟩
 have t:=ord_add_of_lt x nz (neg_ne_zero.mpr h)
  (by rw [ord_neg x h,extended_constant_order];omega)
 rw [add_neg_cancel_right] at t
 exact ⟨t.1,t.2.le.trans le⟩
private theorem wronsk53 {D:KerD45Data} {s:KerD45Syzygy D} {q:K[X]}
  (qn:q≠0) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  {x:L} {w r:ℤ} (qnOrd:ord x (ext (planeMap q))=r)
  (low:ext (planeValue s)≠0∧ord x (ext (planeValue s))≤ -w)
  (high:2*r-w+2≤(((D.gj 1).map jK).rootMultiplicity x:ℤ)) :
  (D.f0.coeff 2).map jK≠0∧(((D.gj 2).map jK).rootMultiplicity x:ℤ)+
  ((D.f0.coeff 2).map jK).rootMultiplicity x≤2*r-w:= by
 have qq:ext (planeMap q)≠0:=(_root_.map_ne_zero ext).mpr
  ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr qn)
 have hh:=native_plane_wronskian_product s 2 1
 have eq1:D.f0.coeff 2=(D.Pj 1).comp (X^2):=D.f0_coeff_even 1
 have eq2:D.f0.coeff 4=(D.Pj 2).comp (X^2):=D.f0_coeff_even 2
 rw [←q2,←eq1,←eq2] at hh
 let U:=D.gj 2*D.f0.coeff 2+D.gj 1*D.f0.coeff 4
 have eq:ext (planeMap U)=(ext (planeMap q))^2*ext (planeValue s):= by
  unfold U
  rw [←hh,map_mul,map_pow,map_pow]
 have rn:U≠0:=by
  intro z
  have zz:=mul_ne_zero (pow_ne_zero 2 qq) low.1
  rw [←eq,z,map_zero,map_zero] at zz
  exact zz rfl
 have nz:U.map jK≠0:=fun z=>rn ((Polynomial.map_injective jK (jK).injective) (by simpa using z))
 have le:((U.map jK).rootMultiplicity x:ℤ)≤2*r-w:=by
  rw [← extended_polynomial_order,eq,ord_mul x (pow_ne_zero 2 qq) low.1,ord_pow x qq,qnOrd]
  have vl:=low.2
  omega
 unfold U at nz le
 rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul] at nz le
 exact cancel53 nz le high
private theorem order53 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (gp:0<n.secondNumerator)
  (up:2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection)
  (fe:n.finalSource=0) {m:ℤ}
  (uC:n.shiftedLoss≤max 0 (2*m-n.wronskianOrder)+2*kind.lowAllowance) :
  kind.isNode=0∧kind.lowAllowance=0∧n.wronskianOrder=2*n.terminalDenominator+n.finalSource ∧
  0<n.secondNumerator-n.firstDirection∧n.secondNumerator-n.firstDirection≤m:=by
 have shape:=plainShape52 pr
 have nn:kind.isNode=0∧kind.lowAllowance=0:= by
  have o:=pr.originY1
  rw [ite_eq_left gp] at o
  cases kind<;>simp [TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance,fe] at o ⊢
 have pg:n.crossPolynomial<n.secondNumerator:=by
  by_contra! ge
  have lo:=(shape.atFar gp ge).2
  omega
 have gg:=(shape.cross gp).1 pg
 have r0:=(shape.basic gp.le).1
 have ur:=shape.pay
 have eq:=pr.wronskian
 have loss:=pr.loss
 have phi:=pr.phi_eq
 clear * - nn gg r0 ur eq loss phi uC up
 omega
private theorem directCost53 {x:L} {R:ℕ} {a b v:L[X]} {o:ℤ}
  (bn:b≠0) (big:34≤R)
  (pay:o+2≤(b.rootMultiplicity x:ℤ)→v≠0∧(a.rootMultiplicity x:ℤ)+v.rootMultiplicity x≤o):
  5*(R:ℤ)-104-20*o-10*a.rootMultiplicity x≤
   3*(max (guarded51 x a b R 34 0) (creditD53 x R a b v):ℕ):= by
 by_cases hi:o+2≤(b.rootMultiplicity x:ℤ)
 ·obtain ⟨vn,lo⟩:=pay hi
  have ok:25≤R∧v≠0∧v.rootMultiplicity x+2≤b.rootMultiplicity x:=⟨by omega,vn,by omega⟩
  rw [creditD53,ite_eq_left ok]
  omega
 simp only [guarded51,cash51,profit51,ite_eq_left big,ite_eq_right bn,extra51]
 omega
def Direct53 (kind:TerminalSiteKind) (n:TerminalPointNumbers) (c p ρ:ℤ):Prop :=
  c=0 → p=0 → 0<n.secondNumerator →
  2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection →
  n.finalSource=0 →
  let xR:=8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource
  34≤xR → 5*xR-104-20*(2*(2*n.terminalDenominator+n.finalSource)-
   (n.secondNumerator-n.firstDirection))-10*n.leading≤3*ρ
theorem NativeAlphaData.TerminalData.direct53 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<482481)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  (cut pole:K[X]) {m0':ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m0')) :
  Direct53 kind (data.pointNumbers x m0') (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))
   (refund49 D cut pole x) :=by
 obtain ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,mθ,kC,uC,vO,pos,cO,zB,yB,oB,
  polar,polarLower,payer,wL,tL,nodes⟩:=
  native_alpha_terminal_plane_orders_credit A B p0 bn qn r p2 q2 r2 data.R_ne Tn data norm width cap primitive x
 let n:=data.pointNumbers x m0'
 obtain ⟨me',allow,three⟩:=atSite.site_values
 intro hc hp gp up fe xR big
 rw [allow] at uC
 obtain ⟨nn,ii,wr,w0,wle⟩:=order53 pr gp up fe uC
 have en:e=0:=me.symm.trans (me'.trans nn)
 obtain ⟨vn,vl⟩:=pos (by clear * - w0 wle;omega)
 rw [map_add] at vn vl
 rw [en,allow,ii] at vl
 have low:=shift53 w0 vn (vl.le.trans (by clear * - wle;omega))
 have pay:=wronsk53 qn q2 (s:=s) (x:=x) wr low
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 rw [nn,extended_polynomial_order] at me'
 rw [extended_polynomial_order,extended_polynomial_order] at ro
 rw [extended_polynomial_order] at aa hc hp
 have rn:((D.ResY.map jK).rootMultiplicity x:ℤ)=xR:=by
  have det:=pr.det_eq
  have ss:=pr.S_eq
  clear * - det ss ro me'
  change _=8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource
  change _=11*_+n.leading+n.finalSource+4*n.resultantDirection at ro
  change n.determinant=2*n.determinantRoot at det
  change n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator at ss
  omega
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 have rs:=directCost53 (R:=(D.ResY.map jK).rootMultiplicity x) nb
  (by clear * - rn big;omega) pay
 rw [aa,rn] at rs
 have mn0:=Int.ofNat_eq_zero.mp me'
 have cn0:=Int.ofNat_eq_zero.mp hc
 have pn0:=Int.ofNat_eq_zero.mp hp
 simp only [refund49,allow,ii,mn0,cn0,pn0,Int.toNat_zero,mul_zero,add_zero,and_self,ite_true]
 exact rs.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
   (max_le_max le_rfl (le_max_left _ _))) (by decide))
