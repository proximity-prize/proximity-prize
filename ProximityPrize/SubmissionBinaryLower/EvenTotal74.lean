import ProximityPrize.SubmissionBinaryLower.BinPack29
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.EvenRows74
set_option linter.all false
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

open BetaKernel.Table
theorem uC7Q {k r₀ w a e G C₀ v i b p₀ c f:ℤ}
 (pl:ubf.Place53 k r₀ w a e G C₀ v i b p₀ 0 0)
 (b0:0≤b) (bi:b≤ i)
 (nn:0≤G) (hd:G%32=0) (hc:c=G-32*((G/32)%2))
 (km:(k-r₀+w)%16=0)
 (fl: -i≤f) (fr:f≤r₀) (fa:a-i-1≤2*f) (fs:f%2=e) :
 PointEven74 i b v k r₀ e w a c (if 0<G then e else 0) G f:=by
 have basics:=pl.basic
 have low:=pl.low
 have S:=pl.src
 have P:=pl.par
 refine ⟨?_,?_,⟨nn,hd,hc,km⟩,⟨fl,fr,fa,fs,by omega⟩,?_⟩
 ·have:=pl.lead
  have:=pl.so
  omega
 ·by_cases h:v=1
  ·exact .inr ⟨h,pl.three h⟩
  exact .inl (by omega)
 by_cases h:G=0
 ·have z:=pl.zero h
  refine .inl ⟨h,if_neg (by omega),(pl.pay.tight h).1,?_,z.hw,?_,?_,?_⟩
  ·by_cases h':i=1
   ·exact .inr (z.src h')
   exact .inl (by omega)
  ·rcases S with s|s
   ·exact .inl s
   exact .inr (z.gap s)
  ·exact or_iff_not_imp_left.mpr (fun e=>z.neg (by omega))
  by_cases h':v=1
  ·obtain ⟨he,hr,hw,hk⟩:=z.hv h'
   exact .inr ⟨he,hr,hw,or_iff_not_imp_left.mpr (fun e=>hk (by omega))⟩
  exact .inl (by omega)
 have hg:0<G:=by omega
 refine .inr ⟨by omega,if_pos hg,(pl.pos hg).1,?_⟩
 obtain t|t:=le_or_gt w (r₀+i)
 ·exact .inl t
 exact .inr ⟨t,pl.peak (by omega) (by omega) (.inr t)⟩

theorem uC7P (data:A.TerminalData B r) (input:NativeInputs A r) (J e:K[X])
 (Jn:J≠0) (en:e≠0) (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
 (hpower:uADC data 5)
 (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
 {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 PointEven74 (ucY D x) (uem D x) (udQ D x)
   n.determinantRoot (2*n.terminalDenominator+n.finalSource) n.finalSource
   (n.secondNumerator-n.firstDirection) n.leading (uf0 5 J x)
   (if 0<n.secondNumerator then n.finalSource else 0) n.secondNumerator n.firstCoefficient:=by
 intro n
 obtain ⟨_,ai,av⟩:=atSite.site_values
 change TerminalPointRows kind n at pr
 have hg:=uk9 5 J Jn x
 have hz:=uk9 5 e en x
 dsimp only at hg hz
 rw[← gPow] at hg
 rw[← dPow] at hz
 have hGdiv:32∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
 have hzdiv:32∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
 have hc:uf0 5 J x=n.secondNumerator-32*((n.secondNumerator/32)%2):=by
  change uf0 5 J x =
    ord x (ext (planeMap (A.secondG B)))-((2^5:ℕ):ℤ)*(ord x (ext (planeMap (A.secondG B)))/((2^5:ℕ):ℤ) % 2)
  have hd':((2^5:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
  rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
 have km:(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))%16=0:=by
  have h:32∣2*(n.secondDenominator+n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)):=hpower x m pr
  omega
 rw[ai,av]
 have one:=uAjE (D:=D) x
 rw[ai] at one
 have one0:0≤uem D x:=by unfold uem;split<;>decide
 have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.cap input.primitive x
 rw[ai,av] at hs
 have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite 1 1 pr
 have ticket:=data.utH input.p2 input.q2 input.r2 1 1 x atSite pr input.bn input.qn direct
 rw[map_one,map_one,ord_one] at ticket
 have pl:=free53 pr hs ticket
 refine uC7Q pl one0 one pr.second_numerator_nonneg
   (Int.dvd_iff_emod_eq_zero.mp hGdiv) hc km pr.uiX ?_ ?_ ?_
 ·have h₁:=pr.cross_polynomial_nonneg
  have h₂:=pr.D_eq
  have h₃:=pr.second_factor
  omega
 ·have h₁:=pr.first_source_simple
  have h₂:=pr.middle_lower
  have h₃:=pr.first_factor
  omega
 have h₁:=pr.second_source_simple
 have h₂:=pr.second_factor
 omega

end
end ProximityPrize.SubmissionBinaryLower.T60
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

open BetaKernel.Table

structure EvenLine74 where
 b:ℤ
 v:ℤ
 k:ℤ
 r:ℤ
 e:ℤ
 w:ℤ
 c:ℤ
 j:ℤ
 g:ℤ
 f:ℤ
 t:ℤ
 h:ℤ

def EvenLine74.val (d:EvenLine74) (i b v k r e w c j G f t h:ℤ):ℤ:=
 100000000*i+d.b*b+d.v*v+d.k*k+d.r*r+d.e*e+d.w*w+d.c*c+d.j*j+d.g*G+d.f*f+d.t*t+d.h*h

def EvenLine74.total (d:EvenLine74) (R₀ z K₀ U y low b v a j c f t₂:ℚ):ℚ:=
 200000000*low+2*d.b*b+2*d.v*v+d.k*K₀+2*d.r*U+2*d.e*y+2*d.w*(524288+z-R₀)+
 2*d.c*c+2*d.j*j+2*d.g*(524288+z)+2*d.f*f+d.t*t₂+d.h*a

def EvenLine74.eligible (d:EvenLine74) (flat:Bool):Prop:=
 if flat then d=⟨-67076932,-65015083,27532732,16636448,5830820,-22467268,7146023,-100000000,8536639,0,-38338361,23323278⟩ else
  0≤d.t ∧ (
  d=⟨-41852423,-73778485,30609576,18914689,-9897803,-22842762,6800069,0,-10492696,10590105,10590105,-13776892⟩ ∨
  d=⟨-54475607,-88502303,32246323,18460210,6443582,-19576194,6786479,0,-18236899,18306049,18306049,-24351248⟩ ∨
  d=⟨-56564734,100000000,44693814,26816288,-24520084,-34081441,7161387,-1245188,-10197310,10404842,10404842,-20809684⟩ ∨
  d=⟨-48680213,-51524029,28583737,16544327,-5464633,-20516770,6511679,0,-10506138,10572848,10572848,-11700076⟩ ∨
  d=⟨-49922026,-65455925,30137944,17252157,-8740360,-22102794,6493428,0,-9592586,9649489,9649489,-11859514⟩ ∨
  d=⟨-51768206,-64728014,29585629,17102110,-7497531,-21547848,6517487,0,-10079672,10099577,10099577,-10653042⟩)

theorem EvenLine74.point {i b v k r₀ e w a c j G f t:ℤ} (d:EvenLine74) {flat:Bool}
 (ok:d.eligible flat) (p:PointEven74 i b v k r₀ e w a c j G f)
 (h0:flat=true → (a-w-r₀)%2=0 ∧ (r₀-f)%4=0 ∧ t=a%2)
 (h1:flat=false → 0≤t ∧ t%2=0 ∧ a+G-w-f≤t+1 ∧ (G=0 ∨ (r₀-f)/2-(r₀-f)/2%2≤t)):
 0≤d.val i b v k r₀ e w c j G f t (a/2):=by
 unfold eligible at ok
 cases flat
 ·rw[if_neg (by decide)] at ok
  rcases ok.2 with rfl|rfl|rfl|rfl|rfl|rfl
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut0 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut1 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut2 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut3 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut4 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut5 (h1 rfl)

 rw[if_pos rfl] at ok
 subst d
 simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut6 (h0 rfl)

theorem EvenLine74.finish {R₀ z k K₀ U y low i b v a j c f t a₂ t₂:ℤ} (d:EvenLine74)
 (hk:2*k=K₀) (hi:i≤low) (ha:2*a=a₂) (ht:d.t*(2*t)≤d.t*t₂)
 (h:0≤d.val i b v k U y (524288+z-R₀) c j (524288+z) f t a):
 0≤d.total R₀ z K₀ U y low b v a₂ j c f t₂:=by
 have ok:0≤200000000*low+2*d.b*b+2*d.v*v+d.k*K₀+2*d.r*U+2*d.e*y+2*d.w*(524288+z-R₀)+
  2*d.c*c+2*d.j*j+2*d.g*(524288+z)+2*d.f*f+d.t*t₂+d.h*a₂:=by
  rw[←hk,←ha]
  unfold val at h
  linarith only[h,ht,hi]
 unfold total
 exact_mod_cast ok

def uAn3 (R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c:ℚ):Prop:=
 ∃ flat:Bool,∀ d:EvenLine74,d.eligible flat →
  0≤d.total R₀ z K₀ U y low b v a j c f (if flat then 2*z₀ else P₀-g+2*D₀-2*z-2)

def uAYk (P:ℤ) (db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g:ℚ):Prop:=
 P=32 → ∃ j c:ℚ, ubf.Band53 P z y j c 0 ∧
  uAn3 R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c ∧
  ∀ d:ubf.Line53,ubf.ub6 .even P d →
   0≤d.total P db dt back δ R₀ z K₀ U y low b v a j c 0 0

theorem fees74 (data:A.TerminalData B r) (input:NativeInputs A r) (J e:K[X])
 (Jn:J≠0) (en:e≠0) (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
 (hpower:uADC data 5) (dr:rationalDerivative (rho data)=0)
 (sites:Finset L)
 (sg:terminalSupport (ext (planeMap (A.secondG B))) ⊆ sites)
 (sr:terminalSupport (ext R) ⊆ sites)
 (sk:terminalSupport (ext A.terminalK) ⊆ sites)
 (sd:terminalSupport (ext (A.terminalD B)) ⊆ sites)
 (sy:terminalSupport (ext (A.terminalY B)) ⊆ sites)
 (sv:uil D ⊆ sites)
 (sb:ui8 D ⊆ sites)
 (sf:terminalSupport (ext A.layer.next) ⊆ sites)
 (st:terminalSupport (ur9 A) ⊆ sites)
 (asum:(∑x∈sites,ord x (ext (planeMap (D.gj 2))))=((D.gj 2).natDegree:ℤ))
 (osum:(∑x∈sites,ord x (ext (planeMap (D.gj 2)))%2)=
   ((uby.denominator (D.gj 2)).natDegree:ℤ)):
 let z₀:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let y₀:=alphaY (C A.eta) B.num B.den
 uAn3 (spatialDegree R) B.den.natDegree (spatialDegree (udG p q r))
  (spatialDegree A.P+spatialDegree B.next+(y₀.natDegree:ℤ):ℤ) y₀.natDegree
  ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (((D.gj 2).natDegree:ℤ)-z₀:ℤ) z₀
  (spatialDegree A.layer.next) A.layer.den.natDegree (spatialDegree A.P) (spatialDegree B.next)
  (ucG.Mass (A.secondG B) y₀ sites) (∑ x∈sites,uf0 5 J x:ℤ):=by
 intro z₀ y₀
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let dd:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let f:=ext A.layer.next
 let lead:=ext (planeMap (D.gj 2))
 let flat:Bool:=decide (ur9 A=0)
 let wt (x:L):ℤ:=if flat then ord x lead%2 else ord x (ur9 A)
 let tt:ℤ:=if flat then 2*z₀ else spatialDegree A.P-spatialDegree B.next+
   2*(A.layer.den.natDegree:ℤ)-2*B.den.natDegree-2
 refine ⟨flat,?_⟩
 intro d ok
 have ha:2*(∑x∈sites,ord x lead/2)=((D.gj 2).natDegree:ℤ)-z₀:=by
  unfold z₀ lead
  rw[←asum,←osum,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _=>by omega)
 have ht:d.t*(2*(∑x∈sites,wt x))≤d.t*tt:=by
  unfold wt tt
  by_cases eq:flat=true
  ·simp only[eq,ite_true,lead,osum,z₀,le_refl]
  have nz:ur9 A≠0:=by simpa [flat] using eq
  unfold EvenLine74.eligible at ok
  rw[if_neg eq] at ok
  simp only[if_neg eq]
  exact mul_le_mul_of_nonneg_left (uD1M data input J e gPow dPow sites st nz) ok.1
 have point (x:L) (_:x∈sites):
  0≤d.val (ucY D x) (uem D x) (udQ D x)
   (ord x k) (2*ord x dd+ord x y) (ord x y) (ord x g-ord x rv)
   (uf0 5 J x) (if 0<ord x g then ord x y else 0)
   (ord x g) (ord x f) (wt x) (ord x lead/2):=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  have pl:=uC7P data input J e Jn en gPow dPow hpower x atSite pr
  have localwt:=uD1J data input.qn J e gPow dPow dr x pr
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  refine d.point (t:=wt x) ok pl ?_ ?_
  ·intro eq
   have nz:ur9 A=0:=by simpa [flat] using eq
   exact ⟨(localwt.1 nz).1,(localwt.1 nz).2,by simp only[wt,eq,ite_true]⟩
  intro eq
  have nz:ur9 A≠0:=by simpa [flat] using eq
  obtain ⟨pos,ev,lb,cb⟩:=localwt.2 nz
  simp only[wt,eq,Bool.false_eq_true,ite_false]
  refine ⟨pos,ev,lb,?_⟩
  by_cases eq₀:n.secondNumerator=0
  ·exact .inl eq₀
  have pg:0<n.secondNumerator:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm eq₀)
  have cf:(2*n.terminalDenominator+n.finalSource-n.firstCoefficient)/2=n.crossPolynomial:=by
   have sf:=pr.second_factor
   have de:=pr.D_eq
   omega
  right
  change (2*ord x dd+ord x y-ord x f)/2=n.crossPolynomial at cf
  rw[cf]
  exact cb pg
 have total:=Finset.sum_nonneg point
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 have hf:spatialDegree f=spatialDegree A.layer.next:=uec _ _ A.layer.next_ne
 have low:=umP D sites
 have valid:=d.finish (R₀:=spatialDegree R) (z:=(B.den.natDegree:ℤ))
  (U:=spatialDegree A.P+spatialDegree B.next+(y₀.natDegree:ℤ)) (y:=(y₀.natDegree:ℤ))
  (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ)) (c:=∑ x∈sites,uf0 5 J x)
  (j:=ucG.Mass (A.secondG B) y₀ sites) (f:=spatialDegree A.layer.next)
  hk low ha ht (by
   simp only[EvenLine74.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW g sites sg,ucW rv sites sr,ucW k sites sk,
    ucW dd sites sd,ucW y sites sy,uo9 D input.cap sites sv,
    urE D sites sb,ucW f sites sf,hf] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold tt at valid
 push_cast at valid ⊢
 exact valid

end
end ProximityPrize.SubmissionBinaryLower.T60

namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem uBTM {H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (caps:ucG.Joint53 H z y j) (extra:H=32→y=2048→z=0→j≤1800∨c≤0) (zn:0≤z) (mn:4*z+2*H≤y)
  (cc:4*c≤4*z+y) (xx:4*x≤8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -H∨Mode53.even=.even)
  (fee:Fee53 .even z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sum:∀(P:ℤ) (d:Line53),ubJ P H → ub6 .even P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
  Band53 (min H 2048) z y j c x ∧ Fee53 .even z y (8*(z:ℚ)+2*K-4*U-4*R) S ∧
  ∀ d:Line53,ub6 .even (min H 2048) d →
   0≤d.total (min H 2048) db dt back δ R z K U y low b v a j c x S:=by
 refine ⟨band53 caps extra zn mn cc xx dz dy dc dx,fee,?_⟩
 have lev:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 intro d eligible
 refine uAh1 hk hi hp ?_ lev d eligible (sum _ d lev eligible)
 exact hl.imp_left (fun h=>le_trans h (neg_le_neg (min_le_left _ _)))
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
