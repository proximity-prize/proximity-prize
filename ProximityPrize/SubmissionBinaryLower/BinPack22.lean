import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.FirstOrder41
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
def uADe (u v w:ℚ):Prop := u=v ∧ w≤u ∨ u=w ∧ v≤u ∨ v=w ∧ u≤v
def ulQ (x:ℕ→ℚ):Prop:=
 uADe (x 10) (x 11) (2*x 8+4*x 14) ∧
 uADe (x 8+x 9-2*x 15+4*((x 18-x 19)/2)) (x 15-2*x 19+4*x 16) (2*(x 17-x 19))
private theorem cyc74 {u v w:E} (un:u≠0) (vn:v≠0) (wn:w≠0) (h:u+v=w) :
 (spatialDegree u≤spatialDegree v∨spatialDegree u≤spatialDegree w) ∧
 (spatialDegree v≤spatialDegree u∨spatialDegree v≤spatialDegree w) ∧
 (spatialDegree w≤spatialDegree u∨spatialDegree w≤spatialDegree v):=by
 have a:v+w=u:=by rw[←h,←add_assoc,add_comm v u,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have b:u+w=v:=by rw[←h,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have hx:=ukm (a ▸ un)
 have hy:=ukm (b ▸ vn)
 have hz:=ukm (h ▸ wn)
 rw[a] at hx
 rw[b] at hy
 rw[h] at hz
 exact ⟨le_max_iff.mp hx,le_max_iff.mp hy,le_max_iff.mp hz⟩
private theorem tr74 (a b c:ℤ) (h:(a≤b∨a≤c)∧(b≤a∨b≤c)∧(c≤a∨c≤b)):
 uADe a b c:=by
 unfold uADe
 push_cast
 rcases (show a=b ∧ c≤a ∨ a=c ∧ b≤a ∨ b=c ∧ a≤b by omega) with q|q|q
 ·exact Or.inl ⟨by exact_mod_cast q.1,by exact_mod_cast q.2⟩
 ·exact Or.inr (Or.inl ⟨by exact_mod_cast q.1,by exact_mod_cast q.2⟩)
 ·exact Or.inr (Or.inr ⟨by exact_mod_cast q.1,by exact_mod_cast q.2⟩)
theorem uBkx (data:A.TerminalData B r) (input:NativeInputs A r) :
  ulQ (terminalCoordinates A B r):=by
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have On:rationalOdd (udN D)≠0:=by
  rw[A.layer.odd_eq]
  exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (plane_ne A.layer.den_ne))
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=udG p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*ud5 s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (udN D))
 let ρ:=spatialDegree R
 let d₁:=spatialDegree A.layer.next
 let dy:ℤ:=A.layer.den.natDegree
 let dp:=spatialDegree A.P
 let d₂:=spatialDegree B.next
 let fo:=spatialDegree (rationalOdd A.layer.next)
 let x:=terminalCoordinates A B r
 have kN:Kd≠0:=data.det_ne
 have Rn:R≠0:=data.R_ne
 constructor
 ·have nzShift:=ukT s p0 q r q2 r2
  have EN:E₀≠0:=mul_ne_zero (plane_ne qn) nzShift
  let b:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
  have cn':=plane_ne (C_ne_zero.mpr ue4.2.1)
  have an:=plane_ne D.ucc
  have rel:Kd+b=E₀:=(utn s p q r p2 q2 r2 R T norm).symm
  have bdeg:spatialDegree b=2*a+4*ρ:=by
   unfold b
   rw[uc8 (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    uc8 cn' (pow_ne_zero _ an),udA an,udA Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have h₀:=cyc74 kN (mul_ne_zero (mul_ne_zero cn' (pow_ne_zero 2 an)) (pow_ne_zero 4 Rn)) EN rel
  change (k≤spatialDegree b∨k≤e)∧(spatialDegree b≤k∨spatialDegree b≤e)∧(e≤k∨e≤spatialDegree b) at h₀
  rw[bdeg] at h₀
  have f:=tr74 k e (2*a+4*ρ) (by omega)
  push_cast at f
  exact f
 have Pn:A.P≠0:=by
  intro z
  have eq:=A.cross_eq B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (plane_ne data.cross_ne)) eq.symm
 have nn:Ndom≠0:=by intro hn;have :=udu;rw[hn,natDegree_zero] at this;exact (by decide : (0:ℕ)≠2097152) this
 have n0:=plane_ne nn
 have βn:=div_ne_zero (plane_ne (mul_ne_zero D.ucc bn)) n0
 change udN D≠0 at βn
 have be:spatialDegree (udN D)=a+h:=by
  unfold udN
  rw[ufz (plane_ne (mul_ne_zero D.ucc bn)) n0,spatialDegree_algebraMap,
   spatialDegree_algebraMap,natDegree_mul D.ucc bn,udu]
  dsimp only[a,h]
  push_cast
  ring
 have de:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have yn:planeMap A.Y≠0:=fun hn=>βn (by rw[de,hn,mul_zero])
 rw[de,uc8 (pow_ne_zero _ A.layer.next_ne) yn,udA A.layer.next_ne] at be
 have we:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have gn:planeMap A.G≠0:=fun hn=>plane_ne qn (by rw[we,hn,zero_pow (by decide),mul_zero])
 have ge:=congrArg spatialDegree we
 rw[spatialDegree_algebraMap,uc8 A.layer.next_ne (pow_ne_zero _ gn),udA gn] at ge
 have eqG:=utm bn q qn q2 width On
 have eQ:=A.uABu bn width
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq
  have dn:=plane_ne A.layer.den_ne
  rw[uc8 A.layer.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at eq
  exact eq
 have h₀:=cyc74 (mul_ne_zero n0 (pow_ne_zero 2 Pn)) (mul_ne_zero yn (pow_ne_zero 2 eQ.1))
   (mul_ne_zero A.layer.next_ne (pow_ne_zero 4 gn)) A.uAu6
 rw[uc8 n0 (pow_ne_zero 2 Pn),uc8 yn (pow_ne_zero 2 eQ.1),
  uc8 A.layer.next_ne (pow_ne_zero 4 gn),udA Pn,udA gn,
  udA eQ.1,spatialDegree_algebraMap,udu,eQ.2] at h₀
 change (q.natDegree:ℤ)=1048576+φ at eqG
 change uADe ((a:ℚ)+h-2*d₁+4*((fo-d₂:ℚ)/2)) ((d₁:ℚ)-2*d₂+4*dy) (2*((dp:ℚ)-d₂))
 rw[show 4*((fo-d₂:ℚ)/2)=2*((fo:ℚ)-d₂) by ring]
 have tt:=tr74 (a+h-2*d₁+2*(fo-d₂)) (d₁-2*d₂+4*dy) (2*(dp-d₂)) (by
  dsimp only[dp,d₁,fo] at *
  clear * - be eqG ge h₀ fdeg
  omega)
 push_cast at tt
 exact tt
structure Geo74 (x:ℕ→ℚ):Prop where
 degrees:DegreeRows x
 tr:ulQ x
theorem uAig (input:NativeInputs A r) (zero:A.secondPhi B=0):
 Geo74 (terminalCoordinates A B r):=by
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 exact ⟨u7r data input,uBkx data input⟩
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
section ProofsMarkAt71
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ucn in
private theorem odd71 (D:ubN) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x ∧
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (ucP.ulj D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ucP.ulj D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem uB7Z (v:K[X]) (x:K) (n:v≠0) (h:2≤ v.rootMultiplicity x):
  v.eval x=0∧v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def uABC (D:ubN):Finset L:=
 (u2S D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def mark71 (D:ubN) (x:L):ℤ:=
 if x∈uABC D then 1 else 0
theorem uCWr (S:Finset L):
  ((∑ x∈S,mark71 D x:ℤ):ℚ)≤terminalCoordinates A B r 22:=by
 unfold mark71
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈uABC D)⊆uABC D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(uABC D).card=(u2S D).card:=by
  rw[uABC,Finset.card_map]
 rw[eq] at le
 change _ ≤ ((u2S D).card:ℚ)
 exact_mod_cast le

private theorem mid71 {n:TerminalPointNumbers} (p:TerminalPointRows .one n)
 (hk:n.determinantRoot=6)
 (hr:2*n.terminalDenominator+n.finalSource=7)
 (hw:n.secondNumerator-n.firstDirection=13)
 (hg:n.secondNumerator=8) (ha:n.leading=4):n.middle<0:=by
 have sr:n.firstCoefficient+2*n.crossPolynomial=7:=by
  have h:=p.second_factor
  have z:=p.D_eq
  omega
 have shift:=p.shift_cap
 have loss:=p.loss
 have phi:=p.phi_eq
 have low:=p.determinant_lower
 have det:=p.det_eq
 have pol:=p.polar_exact
 have fee:=p.middle_plane
 rw[p.umD] at fee
 unfold TerminalPointNumbers.middlePayment at fee
 unfold TerminalPointNumbers.halfPole at low pol fee
 simp only [TerminalSiteKind.lowAllowance] at shift low pol fee
 have j:n.wronskianOrder=7 ∧ n.effectivePole=12 ∨
      7≤n.wronskianOrder ∧ 12≤n.effectivePole ∧ n.effectivePole=n.wronskianOrder+5:=by
  have:=p.effective_pole_nonneg
  omega
 by_contra! mid
 have f:=p.first_factor
 have fo:=p.first_source_simple
 have w:=p.wronskian
 have cr:=p.cross_low
 have d1:=p.first_denominator_nonneg
 have d2:=p.second_denominator_nonneg
 have b:=p.second_factor
 have e:=p.second_source_simple
 omega
theorem uAGU (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hb:uem D x=1) (hk:ord x (ext A.terminalK)=6)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=7)
  (hw:ord x (ext (planeMap (A.secondG B)))-ord x (ext R)=13)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=4):1≤mark71 D x:=by
 have z:x∈ui8 D:=by by_contra hn; simp [uem,hn] at hb
 obtain ⟨i,hi,ix⟩:=Finset.mem_map.mp z
 have one:= (Finset.mem_filter.mp hi).2
 have atNode:x=(algebraMap K L) (BinaryIRSProfile.domain i):=ix.symm
 have site:TerminalSiteAt D x .one:=.one i atNode one
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 have small:=mid71 pr hk hr hw hg ha
 have me:=site.site_values.1
 change ord x (ext (planeMap Ndom))=1 at me
 change ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))<0 at small
 rw[me,atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective] at small
 have nr:(D.gj 1).eval (BinaryIRSProfile.domain i)≠0:=by
  intro h
  have:0<(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=(rootMultiplicity_pos input.bn).mpr h
  omega
 rw[atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective] at ha
 have lead:2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by omega
 have zd:=uB7Z _ _ D.ucc lead
 have h4:(D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0:=by
  rw [coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
  exact zd.1
 have hn:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0:=by
  intro h
  have h2:=congrArg (fun a:K[X] => a.coeff 2) h
  rw [coeff_map,show D.f1.coeff 2=D.gj 1 from D.ukh 1,coeff_zero] at h2
  exact nr h2
 have hd:(D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).natDegree<4:=by
  have hu:=(natDegree_map_le (f:=evalRingHom (BinaryIRSProfile.domain i)) (p:=D.f1)).trans D.uhq.le
  apply lt_of_le_of_ne hu
  intro eq
  exact leadingCoeff_ne_zero.mpr hn (by rw [leadingCoeff,eq];exact h4)
 have cond:i∈u2S D:=Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,one,hn,hd,(odd71 D _).2.trans zd.2⟩
 have mem:x∈uABC D:=Finset.mem_map.mpr ⟨i,cond,atNode.symm⟩
 simp only[mark71,if_pos mem,le_refl]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMarkAt71

section ProofsOuterAt72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 420000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => (algebraMap K L)
local notation (priority:=high) "X" => Polynomial.X
private theorem uDMF (x:L) (a:L[X]) (an:a≠0) (m:a.rootMultiplicity x=1):
 a.eval x=0 ∧ a.derivative.eval x≠0:=by
 have h:a.eval x=0:=(rootMultiplicity_pos an).mp (by omega)
 refine ⟨h,?_⟩
 obtain ⟨u,hu⟩:=(dvd_iff_isRoot.mpr h : X-C x∣a)
 rw[hu,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
 intro hz
 obtain ⟨v,hv⟩:=(dvd_iff_isRoot.mpr hz : X-C x∣u)
 have tw:2≤a.rootMultiplicity x:=(le_rootMultiplicity_iff an).mpr
  ⟨v,by rw[hu,hv,sq,mul_assoc]⟩
 omega

private theorem uAvO (x:L) (a b p:K[X]) (ha:(a.map jK).eval x=0)
 (hd:(a.map jK).derivative.eval x≠0)
 (eq:p^2=(a*b).derivative) (hp:(p.map jK).eval x=0):
 (b.map jK).eval x=0:=by
 have h:=congrArg (fun g:K[X] => (g.map jK).eval x) eq
 rw[Polynomial.map_pow,←derivative_map,Polynomial.map_mul,derivative_mul,eval_pow,hp,zero_pow (by decide),
    eval_add,eval_mul,eval_mul,ha,zero_mul,add_zero] at h
 exact (mul_eq_zero.mp h.symm).resolve_left hd

private theorem uCXD {n:TerminalPointNumbers} (p:TerminalPointRows .exterior n)
 (hr:2*n.terminalDenominator+n.finalSource=6)
 (hg:n.secondNumerator=8):n.wronskianOrder=6:=by
 have cn:=p.coprime_second
 have c:0≤n.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using p.uiX
 have d:=p.D_eq
 have e:=p.second_factor
 have f:=p.wronskian
 have s:=p.first_denominator_nonneg
 have a:=p.cross_low
 have b:=p.cross_upper_first
 omega

theorem uCdQ (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:ord x (ext A.terminalK)=7)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=6)
  (he:ord x (ext (A.terminalY B))=0)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=1):
  (¬ ∃ i:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain i)) ∧
  ((D.gj 2).map jK).eval x=0 ∧ ((D.gj 2).map jK).derivative.eval x≠0 ∧
  ((D.gj 1).map jK).eval x=0 ∧ ((D.gj 0).map jK).eval x=0:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 have non:kind.isNode≠1:=by
  intro eq
  have hh:=pr.originY1 eq
  change ord x (ext (A.terminalY B))=(if 0<ord x (ext (planeMap (A.secondG B))) then 1 else 0) at hh
  clear * - hh he hg;omega
 cases atSite <;> try exact False.elim (non rfl)
 rename_i away
 have hq:ord x (ext (planeMap q))=6:=uCXD pr hr hg
 have qzero:(q.map jK).eval x=0:=by
  rw[ucj] at hq
  exact (rootMultiplicity_pos (map_ne_zero input.qn)).mp (by omega)
 have pzero:(p.map jK).eval x=0:=by
  have hdet:ord x (ext (udG p q r))=2*ord x (ext A.terminalK):=pr.det_eq
  have mn:ext (planeMap Ndom)≠0:=by
   apply (_root_.map_ne_zero _).mpr
   have nn:Ndom≠0:=fun h=> by have t:=ucP.udu;rw[h,natDegree_zero] at t;omega
   exact fun e=>nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
  have kn:ext A.terminalK≠0:=(_root_.map_ne_zero _).mpr data.root_ne
  have dn:ext (udG p q r)≠0:=by rw[data.det,map_pow];exact pow_ne_zero _ kn
  let u:=p^2+q*r
  have eq:ext (planeMap u)=ext (udG p q r)*(ext (planeMap Ndom))^2:=by
   unfold u udG
   rw[map_div₀,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ mn)]
   simp only [map_add,map_pow,map_mul]
  have pos:0<ord x (ext (planeMap u)):=by
   rw[eq,ord_mul x dn (pow_ne_zero _ mn),ord_pow x mn,hdet,hk,usX x away]
   norm_num
  rw[ucj] at pos
  have up:0<(u.map jK).rootMultiplicity x:=by omega
  have un:u.map jK≠0:=fun z=>by rw[z,rootMultiplicity_zero] at up;omega
  have ev:(u.map jK).eval x=0:=(rootMultiplicity_pos un).mp up
  unfold u at ev
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,eval_add,eval_mul,eval_pow,qzero,zero_mul,add_zero] at ev
  exact sq_eq_zero_iff.mp ev
 rw[ucj] at ha
 obtain ⟨az,ad⟩:=uDMF x ((D.gj 2).map jK) (map_ne_zero D.ucc) (by exact_mod_cast ha)
 exact ⟨away,az,ad,uAvO x (D.gj 2) (D.gj 1) q az ad input.q2 qzero,uAvO x (D.gj 2) (D.gj 0) p az ad input.p2 pzero⟩
noncomputable def out72 (D:ubN) (x:L):ℤ:=
 if x∈uiU.spots D then 1 else 0
theorem uCdN (S:Finset L):
  ((∑ x∈S,out72 D x:ℤ):ℚ)≤terminalCoordinates A B r 25:=by
 unfold out72
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈uiU.spots D)⊆uiU.spots D:=fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 change _≤((uiU.spots D).card:ℚ)
 exact_mod_cast le

theorem uAGz (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:ord x (ext A.terminalK)=7)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=6)
  (he:ord x (ext (A.terminalY B))=0)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=1):1≤out72 D x:=by
 obtain ⟨away,az,ad,bz,cz⟩:=uCdQ data input x hk hr he hg ha
 have e:x∈uiU.spots D:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
    ((mem_roots (map_ne_zero D.ucc)).mpr az),away,ad,bz,cz⟩
 unfold out72;rw[if_pos e]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsOuterAt72
end
section
namespace ProximityPrize.SubmissionBinaryLower
set_option maxRecDepth 8000
end ProximityPrize.SubmissionBinaryLower


section UnitTShape60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
structure EFrame (strong:Bool) (j l:ℕ) (i b v k r e w g a z u n D:ℤ):Prop where
 st:ugh.Site i b v k r e w
 an:0≤a
 zn:0≤z
 gd:(2:ℤ)^j∣g
 zd:(2:ℤ)^j∣z
 ord:(2:ℤ)^l*u=z+k-r+w
 lo : -(u%2)≤D
 cases :
  let h:=(2:ℤ)^l
  let d:=h*D
  (g=0∧w≤r+i∧(w<0 → -w≤k)∧(v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) ∧
    (-(k-r+w)≤d∨k-r+w≤d)) ∨
  (4≤g∧z=0∧(v=1 → e=1) ∧
   ((g≤r∧(2*g≤w+r∨2*g-i≤r)∧(5*g≤4*r∨2*g≤w+r) ∧
      (w≤r+i∨w=2*g+a-r)∧w≤2*r+i) ∨
    (k=r-w∧cond strong (g-d≤r+i) (n-n%2≤D)∧(v=1 → 2≤r)∧u=0∧0<n ∧
      (a+2*g-w-r≤h*n∨2*g-r-i≤2*(h*n))) ∨
    (w=2*g+a-r∧w≤2*r+i-4*v∧5*w≤4*g+4*r-2*e+5*i+2∧(v=1 → a=1))))
abbrev Frame:=EFrame true
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem uCTx {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (x:F) {B:FractionRing F[X]} (Bn:B≠0) (dB:rationalDerivative B≠0)
  (ne:B+1≠0) (unit:ord x B=0) :
  ord x (B+1)-ord x (B+1) % 2≤ord x (rationalDerivative B/B):=by
 have d:rationalDerivative (B+1)=rationalDerivative B:=by
  rw[ufR,← map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw[ord_div x dB Bn,unit,sub_zero,← d]
 have lo:=ugV x ne (d.symm ▸ dB)
 omega
private theorem rho_near (data:A.TerminalData B r) (x:L) {f:EL}
  (df:rationalDerivative f≠0) {l:ℕ} (hf:rho data=f^(2^l))
  {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (hz:(data.pointNumbers x m).secondDenominator=0)
  (hF:0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
   ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
   (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
  (hS:0<(data.pointNumbers x m).logSecond) :
  let n:=data.pointNumbers x m
  ord x f=0∧f+1≠0 ∧
   min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
     (2*n.terminalDenominator+n.finalSource)) n.logSecond ≤
    ((2^l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.pointNumbers x m
 have h1:f+1≠0:=by
  intro h
  have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply df
  rw[e,← map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have hp:rho data+1=(f+1)^(2^l):=by rw[hf,add_pow_char_pow _ _ 2 l,one_pow]
 have ea:ext (rhoErrorA data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (rhoErrorB A B)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (rhoErrorA data)+ext (rhoErrorB A B)≠0:=by
  rw[← uwA data,hp]
  exact pow_ne_zero _ h1
 have hm:=ulG x ea eb es
 rw[← uwA data,hp,ord_pow x h1] at hm
 have ⟨oa,ob⟩:=u2r data x
 change ord x (ext (rhoErrorA data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (rhoErrorB A B))=n.logSecond at ob
 have oa':ord x (ext (rhoErrorA data))=n.leading+2*n.secondNumerator-
   (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only[oa,hz,pr.V_eq,pr.S_eq,pr.det_eq]
 rw[oa',ob] at hm
 have hn:0<ord x (f+1):=by
  have hmin:=lt_min hF hS
  have hpos:(0:ℤ)<((2^l:ℕ):ℤ):=by positivity
  by_contra! he
  exact (not_le_of_gt hmin) (hm.trans (mul_nonpos_of_nonneg_of_nonpos hpos.le he))
 have eq:(1:EL)+(f+1)=f:=by
  rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have hunit:=uiJ x (one_ne_zero:(1:EL)≠0) h1 (by simpa only [ord_one] using hn)
 rw[eq,ord_one] at hunit
 exact ⟨hunit.2,h1,hm⟩
theorem flex_frame (strong:Bool) (data:A.TerminalData B r) (input:NativeInputs A r)
  (j l:ℕ) (j1:l+1≤j) (jj:2≤j) (val:strong=true → l+2≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)) (x:L) :
  EFrame strong j l (ucY D x) (uem D x) (udQ D x)
   (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
   (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
   (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
   (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)):=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 let Kx:=n.determinantRoot
 let rX:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 let h:ℤ:=((2^l:ℕ):ℤ)
 let H:ℤ:=((2^j:ℕ):ℤ)
 let d:=ord x (rationalDerivative f/f)
 have he:h=(2:ℤ)^l:=by simp[h]
 have hH:H=(2:ℤ)^j:=by simp[H]
 have hh:0<h:=by dsimp[h]; positivity
 have fn:f≠0:=by
  intro z
  exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have hord:=rho_order data x m pr
 rw[hf,ord_pow x fn] at hord
 change h*ord x f=n.secondDenominator+Kx-rX+w at hord
 have lo : -(ord x f % 2)≤d:=uAPy x fn df
 have hoG:=uk9 j J Jn x
 have hoD:=uk9 j e en x
 dsimp only at hoG hoD
 rw[← gPow] at hoG
 rw[← dPow] at hoD
 have gdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hoG.2.1
 have zdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hoD.2.1
 have gdivInt:(2:ℤ)^j∣n.secondNumerator:=by rw[← hH]; exact gdiv
 have h2:2*h∣H:=by
  rw[he,hH,show (2:ℤ)*2^l=2^(l+1) by rw[pow_succ];ring]
  exact pow_dvd_pow _ j1
 have sI:=u6G data input atSite pr
 have hS:=sI.so
 rw[ai,av]
 change EFrame strong j l kind.lowAllowance (uem D x) kind.threeCredit Kx rX
   n.finalSource w n.secondNumerator n.leading n.secondDenominator (ord x f) (ord x (f+1)) d
 refine ⟨sI,pr.leading_nonneg,pr.second_denominator_nonneg,gdivInt,by rw[←hH];exact zdiv,
  by rw[←he];exact hord,lo,?_⟩
 dsimp only
 rw[←he]
 by_cases g0:n.secondNumerator=0
 ·obtain ⟨_,_,_,hw,hneg,hthree⟩:=ul6 pr g0
  exact Or.inl ⟨g0,hw,hneg,hthree,ugh.uAR7 hh (h2.trans zdiv)
    (by linarith only[hord]) lo⟩
 have gpos:0<n.secondNumerator:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm g0)
 have ve (hv:kind.threeCredit=1):n.finalSource=1:=by
  have nd:∀ k:TerminalSiteKind,k.threeCredit=1 → k.isNode=1:=by
   intro k; cases k<;>decide
  rw[pr.originY1 (nd kind hv),ite_eq_left gpos]
 have hz:n.secondDenominator=0:=by
  rcases pr.coprime_second with a | a
  ·exact (g0 a).elim
  ·exact a
 have hG4 (st:strong=true):4*h≤n.secondNumerator:=by
  have h4:4*h∣H:=by
   rw[he,hH,show (4:ℤ)=2^2 by decide,←pow_add,add_comm]
   exact pow_dvd_pow _ (val st)
  exact Int.le_of_dvd gpos (h4.trans gdiv)
 have G8:4≤n.secondNumerator:=by
  have:=Int.le_of_dvd gpos ((pow_dvd_pow (2:ℤ) jj).trans gdivInt)
  exact this
 refine Or.inr ⟨G8,hz,ve,?_⟩
 by_cases far:n.secondNumerator ≤ rX ∧
   (2*n.secondNumerator≤w+rX∨2*n.secondNumerator-kind.lowAllowance≤rX)
 ·have wu:w≤2*rX+kind.lowAllowance:=by
   by_cases wr:w ≤ rX
   ·have:=sI.ii
    omega
   obtain ⟨_,_,_,_,main | corner⟩:=uAnQ pr G8 (lt_of_not_ge wr)
   ·obtain ⟨_,_,cap,_⟩:=main
    have:=sI.vn
    unfold w rX at *
    omega
   ·obtain ⟨one,_,eq,_⟩:=corner
    unfold w rX at *
    omega
  have wide:5*n.secondNumerator≤4*rX∨2*n.secondNumerator≤ w+rX:=by
   rcases far.2 with h1|h2
   ·exact Or.inr h1
   ·have:=sI.iv
    have:=sI.vn
    exact Or.inl (by omega)
  have shape:w≤rX+kind.lowAllowance∨w=2*n.secondNumerator+n.leading-rX:=by
   by_cases lt:w≤rX+kind.lowAllowance
   ·exact Or.inl lt
   have wr:rX<w:=by have:=sI.ii; omega
   obtain ⟨_,_,_,_,main | corner⟩:=uAnQ pr G8 wr
   ·exact Or.inr main.1
   ·obtain ⟨one,_,eq,_⟩:=corner
    unfold w rX at *
    omega
  exact Or.inl ⟨far.1,far.2,wide,shape,wu⟩
 right
 have far0:rX<2*n.secondNumerator-kind.lowAllowance:=by
  by_contra! h
  have:=sI.iv
  have:=sI.vn
  exact far ⟨by omega,Or.inr h⟩
 have far1 (hwr:w≤ rX):w+rX<2*n.secondNumerator:=by
  by_contra! h
  exact far ⟨by omega,Or.inl h⟩
 have near (hC:n.crossPolynomial<n.secondNumerator)
   (hF:0<n.leading+2*n.secondNumerator-w-rX)
   (wBound:strong=true → Kx=rX-w → rX+kind.lowAllowance<n.secondNumerator → w-n.secondNumerator+h≤kind.lowAllowance) :
   Kx=rX-w∧cond strong (n.secondNumerator-h*d≤rX+kind.lowAllowance) (ord x (f+1)-ord x (f+1)%2≤d) ∧
    (kind.threeCredit=1 → 2≤rX)∧ord x f=0∧0<ord x (f+1) ∧
    (n.leading+2*n.secondNumerator-w-rX≤h*ord x (f+1) ∨
     2*n.secondNumerator-rX-kind.lowAllowance≤2*(h*ord x (f+1))):=by
  obtain ⟨_,_,_,hLS,hthree⟩:=ukb pr gpos hC
  obtain ⟨unit,h1,hn⟩:=rho_near data x df hf pr hz hF hLS
  have hK:Kx=rX-w:=by rw[unit,hz,mul_zero,zero_add] at hord; omega
  have hlog:=uCTx x fn df h1 unit
  have hc:2*n.crossPolynomial ≤ rX+kind.lowAllowance:=by
   have hp:=(uod pr).1
   have hl:=pr.uiX
   linarith only[hp,hl]
  have hlog':=mul_le_mul_of_nonneg_left hlog hh.le
  refine ⟨hK,?_,hthree,unit,?_,?_⟩
  ·cases st:strong
   ·exact hlog
   by_cases easy:n.secondNumerator≤rX+kind.lowAllowance
   ·have nonneg:0≤d:=by rw[unit] at lo;omega
    have :=mul_nonneg hh.le nonneg
    exact (sub_le_self _ this).trans easy
   exact ugh.uAVj hh (h2.trans gdiv) hc pr.cross_polynomial_nonneg
     pr.first_denominator_nonneg pr.leading_nonneg (wBound st hK (lt_of_not_ge easy)) hlog' hn
  ·by_contra! hp
   exact (not_le_of_gt (lt_min hF hLS)) (hn.trans (mul_nonpos_of_nonneg_of_nonpos hh.le hp))
  rcases min_le_iff.mp hn with ha|hb
  ·exact Or.inl ha
  ·right
   have fd:=pr.first_denominator_nonneg
   unfold TerminalPointNumbers.logSecond at hb
   linarith only[fd,hb,hc]
 by_cases hwr:w ≤ rX
 ·have hC:n.crossPolynomial<n.secondNumerator:=by
   by_contra! hc
   have hb:=(unb pr gpos hc).2.1
   linarith only[hb,far0,sI.iv,sI.vn,G8]
  left
  apply near hC
  ·linarith only[pr.leading_nonneg,far1 hwr]
  ·intro st hK small
   linarith only[hS,hK,sI.vn,sI.bn,sI.ii,hG4 st,small,hh]
 ·obtain ⟨hC,_,_,_,main | corner⟩:=uAnQ pr G8 (lt_of_not_ge hwr)
  ·obtain ⟨we,_,wu,_,pay,_⟩:=main
   exact Or.inr ⟨we,wu,pay,fun v => ((uod pr).2.2.2.2.2.2.2.2.1 v).2.1⟩
  ·obtain ⟨i1,_,ww,_,rr,hF,_⟩:=corner
   left
   exact near hC hF (by intro st _ _; linarith only[ww,rr,hG4 st,G8,i1])
theorem at_frame (data:A.TerminalData B r) (input:NativeInputs A r)
  (j l:ℕ) (j2:l+2≤j) (hl:l+3≤j∨l≤1)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)) (x:L) :
  Frame j l (ucY D x) (uem D x) (udQ D x)
   (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
   (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
   (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
   (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)):=by
 exact flex_frame true data input j l (by omega) (by omega) (fun _ => j2)
  J e Jn en gPow dPow f df hf x
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTShape60

section UnitTThird60
namespace ProximityPrize.SubmissionBinaryLower.T60
open Polynomial ubQ ufC
open scoped BigOperators Classical
section
set_option maxHeartbeats 360000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {F:Type*} [Field F] [CharP F 2]
noncomputable def twist (a:F) (p:F[X]):=hasseDeriv 2 p+C a*p.derivative
lemma tw_mul (a:F) (p q:F[X]) :
  twist a (p*q)=p*twist a q+p.derivative*q.derivative+twist a p*q:=by
 unfold twist
 rw[hasseDeriv_mul,derivative_mul]
 have h:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[h]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one]
 ring
lemma tw_add (a:F) (p q:F[X]):twist a (p+q)=twist a p+twist a q:=by
 unfold twist
 rw[map_add,map_add,mul_add]
 ring
lemma tw_four (a:F) (p q:F[X]):twist a (p^4*q)=p^4*twist a q:=by
 have h1:(p^4).derivative=0:=by
  rw[←hasseDeriv_one]
  exact unl 2 1 (by decide) p
 have h2:hasseDeriv 2 (p^4)=0:=unl 2 2 (by decide) p
 rw[tw_mul]
 simp only[twist,h1,h2,zero_mul,mul_zero,add_zero]
lemma tw_sq (a x:F) (p:F[X]) :
  twist a ((X-C x)^2*p)=(X-C x)^2*twist a p+p:=by
 have h1:((X-C x)^2).derivative=0:=by
  rw[← hasseDeriv_one]
  exact unl 1 1 (by decide) _
 have h2:hasseDeriv 2 ((X-C x)^2)=1:=by
  have hh:=uw0 1 (X-C x:F[X])
  simpa only [mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using hh
 rw[tw_mul]
 simp only[twist,h1,h2,zero_mul,mul_zero,add_zero,one_mul]
lemma tw_Y (a:F) (p q:F[X]):twist (a^2) (alphaY (C a) p q)=0:=by
 have h0:twist (a^2) (p^4)=0:=by
  unfold twist
  have h1:(p^4).derivative=0:=by
   rw[← hasseDeriv_one]
   exact unl 2 1 (by decide) p
  have h2:hasseDeriv 2 (p^4)=0:=unl 2 2 (by decide) p
  rw[h1,h2,mul_zero,add_zero]
 have h1:hasseDeriv 2 (X:F[X])=0 :=
  hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw[natDegree_X];decide)
 have h2:twist (a^2) (X^2)=1:=by
  have hd:((X:F[X])^2).derivative=0:=by
   rw[←hasseDeriv_one]
   exact unl 1 1 (by decide) _
  have hh:=uw0 1 (X:F[X])
  rw[twist,hd,mul_zero,add_zero]
  simpa only [mul_one,hasseDeriv_one,derivative_X,one_pow] using hh
 have h3:twist (a^2) (C (a^2))=0:=by
  rw[twist,derivative_C,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by simp),mul_zero,add_zero]
 rw[alphaY,tw_add,h0,tw_four,tw_add,←map_pow,tw_mul,h3,derivative_C,h2]
 simp only[twist,h1,derivative_X,mul_one,zero_mul,add_zero,zero_add,CharTwo.add_self_eq_zero,mul_zero]
lemma tw_bound (a x:F) (p:F[X]) (h:twist a p≠0) :
  4*(p.rootMultiplicity x/4)≤(twist a p).rootMultiplicity x:=by
 let n:=p.rootMultiplicity x/4
 have d:(X-C x)^(4*n)∣p :=
  (pow_dvd_pow _ (Nat.mul_div_le _ _)).trans (pow_rootMultiplicity_dvd p x)
 obtain ⟨u,hu⟩:=d
 apply (le_rootMultiplicity_iff h).mpr
 change (X-C x)^(4*n)∣twist a p
 rw[hu,mul_comm 4 n,pow_mul,tw_four]
 exact dvd_mul_right _ _
lemma tw_sharp (a x:F) (p:F[X]) (h:2≤p.rootMultiplicity x % 4) (pn:p≠0) :
  twist a p≠0∧p.rootMultiplicity x≤(twist a p).rootMultiplicity x+2:=by
 let n:=p.rootMultiplicity x/4
 let j:=p.rootMultiplicity x % 4-2
 let z:=X-C x
 have he:p.rootMultiplicity x=4*n+2+j:=by unfold n j; omega
 obtain ⟨u,hu⟩:=pow_rootMultiplicity_dvd p x
 have eq:p=(z^n)^4*(z^2*(z^j*u)):=by
  rw[← pow_mul,mul_comm n,← mul_assoc,← mul_assoc,← pow_add,← pow_add,←he]; exact hu
 have de:twist a p=(z^n)^4*(z^2*twist a (z^j*u)+z^j*u):=by
  rw[eq,tw_four,tw_sq]
 have hz:z≠0:=X_sub_C_ne_zero x
 have nh:twist a p≠0:=by
  rw[de]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz)) ?_
  intro ht
  have dd:z^2∣z^j*u:=by
   rw[eq_neg_of_add_eq_zero_right ht]
   exact dvd_neg.mpr (dvd_mul_right _ _)
  have dh:z^(4*n+2+2)∣p:=by
   rw[eq,pow_add,pow_add,mul_assoc,mul_comm 4 n,pow_mul]
   exact mul_dvd_mul_left _ (mul_dvd_mul_left _ dd)
  have hbig:=(le_rootMultiplicity_iff pn).mpr dh
  unfold j at he
  omega
 refine ⟨nh,?_⟩
 have dj:z^j∣z^2*twist a (z^j*u)+z^j*u:=by
  apply dvd_add _ (dvd_mul_right _ _)
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by unfold j;omega)) _
 have dd:z^(4*n+j)∣twist a p:=by
  rw[de,pow_add,mul_comm 4 n,pow_mul]
  exact mul_dvd_mul_left _ dj
 have:=(le_rootMultiplicity_iff nh).mpr dd
 omega
lemma tw_sum [IsAlgClosed F] (a:F) (p:F[X]) (S:Finset F)
  (sub:p.roots.toFinset ⊆ S) :
  ∑ x∈S,(((twist a p).rootMultiplicity x:ℤ)-p.rootMultiplicity x)≤0:=by
 rw[Finset.sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum,
  ujo p S sub,sub_nonpos,Int.ofNat_le]
 apply (uj9 _ S).trans
 apply (natDegree_add_le _ _).trans
 refine max_le (natDegree_hasseDeriv_le _ _) ?_
 apply (natDegree_mul_le.trans ?_)
 rw[natDegree_C,zero_add]
 exact (natDegree_derivative_le _).trans (Nat.sub_le _ _)
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
variable [PerfectRing F 2]
noncomputable def mpol (y:F[X]) (f:E):F[X] :=
 y*(ratModel f).num*(ratModel f).denom^3
lemma mpol_ne {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0):mpol y f≠0 :=
 mul_ne_zero (mul_ne_zero yn (RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr fn)))
  (pow_ne_zero _ (ratModel f).denom_ne_zero)
noncomputable def twcost (a:F) (p:F[X]) (x:F):ℤ :=
 ((twist a p).rootMultiplicity x:ℤ)-p.rootMultiplicity x
lemma mpol_ord {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0) (x:F) :
  ((mpol y f).rootMultiplicity x:ℤ) =
    y.rootMultiplicity x+ord x f+4*((ratModel f).denom.rootMultiplicity x:ℤ):=by
 let P:=(ratModel f).num
 let Q:=(ratModel f).denom
 have pn:P≠0:=RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr fn)
 have qn:Q≠0:=(ratModel f).denom_ne_zero
 have hm:mpol y f=y*P*Q*Q*Q:=by change y*P*Q^3=_;ring
 change _=(y.rootMultiplicity x:ℤ)+((P.rootMultiplicity x:ℤ)-Q.rootMultiplicity x) +
   4*(Q.rootMultiplicity x:ℤ)
 rw[hm,rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero yn pn) qn) qn) qn),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero yn pn) qn) qn),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero yn pn) qn),rootMultiplicity_mul (mul_ne_zero yn pn)]
 omega
lemma tw_local {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0) (x a:F) :
  let p:=mpol y f
  let m:=((y.rootMultiplicity x:ℤ)+ord x f)%4
  (twist a p=0 → m≤1) ∧
  (twist a p≠0 → -2≤twcost a p x ∧ -m≤twcost a p x):=by
 intro p m
 have hm:m=(p.rootMultiplicity x:ℤ)%4:=by
  dsimp only[p,m];rw[mpol_ord yn fn];omega
 have hs:=fun h => tw_sharp a x p h (mpol_ne yn fn)
 constructor
 ·intro hz
  by_contra! ng
  exact (hs (by omega)).1 hz
 intro hn
 unfold twcost
 have hb:=tw_bound a x p hn
 by_cases h:2≤p.rootMultiplicity x % 4
 ·have:=(hs h).2
  omega
 omega
lemma tw_near {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0) (fp:f+1≠0)
  (x a:F) (hu:ord x f=0) (ty:twist a y=0) (nz:twist a (mpol y f)≠0) :
  4*(((y.rootMultiplicity x:ℤ)+ord x (f+1))/4) ≤
   y.rootMultiplicity x+twcost a (mpol y f) x:=by
 let P:=(ratModel f).num
 let Q:=(ratModel f).denom
 have qn:Q≠0:=(ratModel f).denom_ne_zero
 have eq:f+1=ι (P+Q)/ι Q:=by
  have fr:f=ι P/ι Q:=by
   apply ratModel.injective
   rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
   exact (ratModel f).num_div_denom.symm
  have ne:ι Q≠0:=by
   intro h;exact qn (IsFractionRing.injective F[X] E (by rw[h,map_zero]))
  rw[map_add,add_div,div_self ne,←fr]
 have nn:P+Q≠0:=by
  intro h;apply fp;rw[eq,h,map_zero,zero_div]
 let r:=y*(P+Q)*Q^3
 have eq':twist a r=twist a (mpol y f):=by
  have hr:r=mpol y f+Q^4*y:=by change y*(P+Q)*Q^3=y*P*Q^3+Q^4*y;ring
  rw[hr,tw_add,tw_four,ty,mul_zero,add_zero]
 have h:=tw_bound a x r (by rw[eq'];exact nz)
 rw[eq'] at h
 have rm:(r.rootMultiplicity x:ℤ)=y.rootMultiplicity x+ord x (f+1) +
   4*(Q.rootMultiplicity x:ℤ):=by
  have hr:r=y*(P+Q)*Q*Q*Q:=by unfold r;ring
  rw[hr,rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero yn nn) qn) qn) qn),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero yn nn) qn) qn),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero yn nn) qn),rootMultiplicity_mul (mul_ne_zero yn nn),
   eq,uo4 x nn qn]
  omega
 unfold twcost
 have ho:=mpol_ord yn fn x
 change ((mpol y f).rootMultiplicity x:ℤ)=_+_+4*(Q.rootMultiplicity x:ℤ) at ho
 omega
end
section
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
structure HPass (g u n y:ℤ):Prop where
 hl : -2≤y
 h0:g=0 → u%4=0 → 0≤y
 h1:u%4=0 → -1≤y
 hs:g=8 → 0<u → u%4=1 → 0≤y
 hn:u=0 → 0<n → n-2≤y∧(4≤n → 3≤y)
def HFlat (g z u n d:ℤ):Prop :=
 u=0 → 0<n → z=0 → g=8 → 4≤d∧(4≤n → 12≤d)
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma add_one {f:E} (df:rationalDerivative f≠0):f+1≠0:=by
 intro h
 have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
 apply df
 rw[e,← map_one (algebraMap F[X] E),ufU,derivative_one,map_zero]
theorem hpass (x:F) (J e:F[X]) (Jn:J≠0) (en:e≠0)
   (f:E) (fn:f≠0) (df:rationalDerivative f≠0)
   (g z:ℤ) (gm:g=8*(J.rootMultiplicity x:ℤ)) (zm:z=8*(e.rootMultiplicity x:ℤ)) :
  let m:=hasseR J e (ratModel f).num (ratModel f).denom
  (m≠0 → HPass g (ord x f) (ord x (f+1)) (ord x m - |ord x f|)) ∧
  (m=0 → HFlat g z (ord x f) (ord x (f+1)) (2*ord x (rationalDerivative f/f))):=by
 intro m
 obtain ⟨pn,qn,cop,ofr,lr,_,nu⟩:=utr f fn
 have no:=nu (add_one df) x
 constructor
 ·intro nz
  refine ⟨?_,?_,?_,?_,?_⟩
  ·exact uAFp x Jn pn qn cop nz
  ·intro g0 h
   exact (u0Q x Jn pn qn cop nz (Int.dvd_iff_emod_eq_zero.mpr h)).2 (by omega)
  ·intro h
   exact (u0Q x Jn pn qn cop nz (Int.dvd_iff_emod_eq_zero.mpr h)).1
  ·intro g8 hp h
   exact uAFq x Jn pn qn cop nz (by omega) hp h
  ·intro u0 np
   have hn:=u2H x Jn pn qn cop nz u0
   rw[u0,abs_zero,sub_zero,no u0]
   rw[no u0] at np
   exact ⟨hn.1 (by omega),fun ge => hn.2 (by omega)⟩
 ·intro hz u0 np z0 g8
  obtain ⟨wn,wo⟩:=lr df
  have hn:=uAzn x Jn en pn qn cop wn hz (by omega) (by omega) u0
  rw[wo x,u0,abs_zero,sub_zero,no u0]
  rw[no u0] at np
  have h2:=hn.1 (by omega)
  have h6:=hn.2
  omega
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {i b v k r e w g a d u z n y c:ℤ}
section
end
section
end
section
end
section
end
section
end
section
variable {D:ℤ} {j l:ℕ}
end
section
end
section
end
section
variable {D:ℤ} {j l:ℕ}
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTThird60

section UnitTZHNilNew66
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}

end ProximityPrize.SubmissionBinaryLower.T60
end UnitTZHNilNew66

section UnitTZH4New66
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTZH4New66

section UnitTDeep66
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.u3X
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 900000
section
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma nz {a:E} (da:rationalDerivative a≠0) : a≠0 := by
 intro eq
 apply da
 exact (uh9 a).mpr ⟨0,by rw[eq,zero_pow (by decide)]⟩
lemma uAcw (x:F) {A R:E} (An:A≠0) (dA:rationalDerivative A≠0)
    (dR:rationalDerivative R≠0) (l:ℕ) (form:rationalDerivative A=R^(2^l)) :
    ord x A-ord x A%2-(2:ℤ)^l ≤
      (2:ℤ)^l*ord x (rationalDerivative R) := by
 have h:=ugV x An dA
 rw[form,ord_pow x (nz dR),Nat.cast_pow,Nat.cast_ofNat] at h
 have p:=ugV x (nz dR) dR
 have q:=mul_le_mul_of_nonneg_left (show ord x R-1≤ord x (rationalDerivative R) by omega)
    (show 0≤(2:ℤ)^l by positivity)
 rw[mul_sub,mul_one] at q
 omega
lemma near_bound (x:F) {y₀ f R U:E} (Yn:y₀≠0) (df:rationalDerivative f≠0)
    (dR:rationalDerivative R≠0) (l:ℕ) (form:rationalDerivative (y₀*f)=R^(2^l))
    (dy:rationalDerivative y₀=(U^2)^(2^l)) :
    ord x y₀+ord x (f+1)-(ord x y₀+ord x (f+1))%2-(2:ℤ)^l ≤
      (2:ℤ)^l*ord x (rationalDerivative R) := by
 have dx:rationalDerivative (R+U^2)=rationalDerivative R:=by
  rw[ufR,(uh9 (U^2)).mpr ⟨U,rfl⟩,add_zero]
 have dxn:rationalDerivative (R+U^2)≠0:=by rw[dx];exact dR
 have eq:rationalDerivative (y₀*(f+1))=(R+U^2)^(2^l):=by
  rw[mul_add,mul_one,ufR,form,dy,add_pow_char_pow _ _ 2 l]
 have de:rationalDerivative (y₀*(f+1))≠0:=by rw[eq]; exact pow_ne_zero _ (nz dxn)
 have h:=uAcw x (mul_ne_zero Yn (add_one df)) de dxn l eq
 rw[ord_mul x Yn (add_one df),dx] at h
 exact h

lemma rounded {E₀ W z d:ℤ} (dp:0<d) (dv:2*d∣W-z)
    (low:z+E₀-E₀%2-d≤W) :
    (0≤E₀ → 0≤W-z) ∧ (E₀<0 → 2*E₀-2≤W-z) := by
 have h:0≤W-z ∨ W-z≤ -(2*d):=by
  by_cases hn:0≤W-z
  ·exact .inl hn
  have t:=Int.le_of_dvd (show 0< -(W-z) by omega) (dvd_neg.mpr dv)
  exact .inr (by omega)
 rcases h with h|h
 ·omega
 have ne:E₀≠0:=by intro e;rw[e] at low;omega
 omega
lemma small_zero (x:F) {A R:E} (An:A≠0) (dA:rationalDerivative A≠0)
    (dR:rationalDerivative R≠0) (l:ℕ) (form:rationalDerivative A=R^(2^l))
    (z:ℤ) (zd:2*(2:ℤ)^l∣z) :
    let m:=ord x A-z
    let y:=(2:ℤ)^l*ord x (rationalDerivative R)-ord x A
    (0≤m → -m≤y) ∧ (m<0 → m-2≤y) := by
 dsimp only
 have d0:=uAcw x An dA dR l form
 have even:2∣z:=dvd_trans (dvd_mul_right _ _) zd
 have parity:(ord x A-z)%2=ord x A%2:=by omega
 have ds:2∣ord x (rationalDerivative R):=by
  have rn:rationalOdd R≠0:=by intro h;apply dR;rw[rationalDerivative,h,zero_pow (by decide)]
  rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
 have d1:2*(2:ℤ)^l∣(2:ℤ)^l*ord x (rationalDerivative R):=by
  rw[mul_comm (2:ℤ)];exact mul_dvd_mul_left _ ds
 have h:=rounded (E₀:=ord x A-z) (by positivity) (dvd_sub d1 zd) (by rw[parity];omega)
 omega

lemma sum_power [IsAlgClosed F] {A R:E} (An:A≠0) (dA:rationalDerivative A≠0)
    (dR:rationalDerivative R≠0) (l:ℕ) (form:rationalDerivative A=R^(2^l))
    (S:Finset F) (cover:terminalSupport (rationalDerivative R) ⊆ S)
    (cover':terminalSupport A ⊆ S) :
    (∑x∈S,((2:ℤ)^l*ord x (rationalDerivative R)-ord x A))≤0 := by
 rw[Finset.sum_sub_distrib,←Finset.mul_sum,ucW _ _ cover,ucW _ _ cover']
 have h:=utG An dA
 have h':=utG (nz dR) dR
 rw[ufz dA An,form,udA (nz dR),Nat.cast_pow,Nat.cast_ofNat] at h
 rw[ufz dR (nz dR)] at h'
 have k:=mul_le_mul_of_nonneg_left (show spatialDegree (rationalDerivative R)≤spatialDegree R by omega)
  (show 0≤(2:ℤ)^l by positivity)
 omega

lemma sum_first [IsAlgClosed F] {A:E} (An:A≠0) (dA:rationalDerivative A≠0)
    (S:Finset F) (cover:terminalSupport (rationalDerivative A) ⊆ S)
    (cover':terminalSupport A ⊆ S) :
    (∑x∈S,(ord x (rationalDerivative A)-ord x A))≤0:=by
 rw[Finset.sum_sub_distrib,ucW _ _ cover,ucW _ _ cover']
 have h:=utG An dA
 rw[ufz dA An] at h
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60.u3X
end UnitTDeep66
end
