import ProximityPrize.SubmissionBinaryLower.EvenWeight74
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
set_option Elab.async false
set_option linter.all false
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
 (b0:0<=b) (bi:b<= i)
 (nn:0<=G) (hd:G%32=0) (hc:c=G-32*((G/32)%2))
 (km:(k-r₀+w)%16=0)
 (fl: -i<=f) (fr:f<=r₀) (fa:a-i-1<=2*f) (fs:f%2=e) :
 PointEven74 i b v k r₀ e w a c (if 0<G then e else 0) G f:=by
 have basics:=pl.basic
 have low:=pl.low
 have S:=pl.src
 have P:=pl.par
 refine ⟨?_,?_,⟨nn,hd,hc,km⟩,⟨fl,fr,fa,fs,by omega⟩,?_⟩
 .have:=pl.lead
  have:=pl.so
  omega
 .by_cases h:v=1
  .exact .inr ⟨h,pl.three h⟩
  exact .inl (by omega)
 by_cases h:G=0
 .have z:=pl.zero h
  refine .inl ⟨h,if_neg (by omega),(pl.pay.tight h).1,?_,z.hw,?_,?_,?_⟩
  .by_cases h':i=1
   .exact .inr (z.src h')
   exact .inl (by omega)
  .rcases S with s|s
   .exact .inl s
   exact .inr (z.gap s)
  .exact or_iff_not_imp_left.mpr (fun e=>z.neg (by omega))
  by_cases h':v=1
  .obtain ⟨he,hr,hw,hk⟩:=z.hv h'
   exact .inr ⟨he,hr,hw,or_iff_not_imp_left.mpr (fun e=>hk (by omega))⟩
  exact .inl (by omega)
 have hg:0<G:=by omega
 refine .inr ⟨by omega,if_pos hg,(pl.pos hg).1,?_⟩
 obtain t|t:=le_or_gt w (r₀+i)
 .exact .inl t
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
 rw[<- gPow] at hg
 rw[<- dPow] at hz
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
 have one0:0<=uem D x:=by unfold uem;split<;>decide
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
 .have h₁:=pr.cross_polynomial_nonneg
  have h₂:=pr.D_eq
  have h₃:=pr.second_factor
  omega
 .have h₁:=pr.first_source_simple
  have h₂:=pr.middle_lower
  have h₃:=pr.first_factor
  omega
 have h₁:=pr.second_source_simple
 have h₂:=pr.second_factor
 omega
structure PointEven76 (H i b v k r e w a c j G f:ℤ):Prop where
 base:0<= i/\0<=b/\b<= i/\0<=v/\v+i<=1/\ -i<=k/\0<=r/\0<=e/\e<=1/\0<=a/\2*w-r-6*i<=4*k/\4*v-3*i+b<=2*k-w
 three:v=0 \/ (v=1 /\ a=1/\w+4<=2*k/\1<=r)
 ords:0<=G /\ G%H=0 /\ c=G-H*((G/H)%2) /\ (k-r+w)%(H/2)=0
 fst: -i<=f /\ f<=r /\ a-i-1<=2*f /\ f%2=e /\ (r-f)%2=0
 branches:(G=0 /\ j=0 /\ 2*w-2*i<=a /\ (i=0 \/ e=0) /\ w<=r+i /\ (e=0 \/ w<r) /\ (0<=w \/ -w<=k) /\
   (v=0 \/ (e=0 /\ 2<=r /\ w<=0 /\ (0<=w \/ 1-w<=k)))) \/
   (H<=G /\ j=e /\ i+v<=e /\ (w<=r+i \/ (r+i<w /\ w=2*G+a-r /\ w<=2*r+i-4*v /\ 5*w<=4*G+4*r-2*e+5*i+2)))
theorem uC7Q76 {H k r₀ w a e G C₀ v i b p₀ c f:ℤ}
 (pl:ubf.Place53 k r₀ w a e G C₀ v i b p₀ 0 0)
 (b0:0<=b) (bi:b<= i)
 (Hlarge:32<=H) (gap:G=0\/H<=G) (nn:0<=G) (hd:G%H=0) (hc:c=G-H*((G/H)%2))
 (km:(k-r₀+w)%(H/2)=0)
 (fl: -i<=f) (fr:f<=r₀) (fa:a-i-1<=2*f) (fs:f%2=e) :
 PointEven76 H i b v k r₀ e w a c (if 0<G then e else 0) G f:=by
 have basics:=pl.basic
 have low:=pl.low
 have S:=pl.src
 have P:=pl.par
 refine ⟨?_,?_,⟨nn,hd,hc,km⟩,⟨fl,fr,fa,fs,by omega⟩,?_⟩
 .have:=pl.lead
  have:=pl.so
  omega
 .by_cases h:v=1
  .exact .inr ⟨h,pl.three h⟩
  exact .inl (by omega)
 by_cases h:G=0
 .have z:=pl.zero h
  refine .inl ⟨h,if_neg (by omega),(pl.pay.tight h).1,?_,z.hw,?_,?_,?_⟩
  .by_cases h':i=1
   .exact .inr (z.src h')
   exact .inl (by omega)
  .rcases S with s|s
   .exact .inl s
   exact .inr (z.gap s)
  .exact or_iff_not_imp_left.mpr (fun e=>z.neg (by omega))
  by_cases h':v=1
  .obtain ⟨he,hr,hw,hk⟩:=z.hv h'
   exact .inr ⟨he,hr,hw,or_iff_not_imp_left.mpr (fun e=>hk (by omega))⟩
  exact .inl (by omega)
 have hg:0<G:=by omega
 refine .inr ⟨gap.resolve_left h,if_pos hg,(pl.pos hg).1,?_⟩
 obtain t|t:=le_or_gt w (r₀+i)
 .exact .inl t
 exact .inr ⟨t,pl.peak (by omega) (by omega) (.inr t)⟩
theorem uC7P76 (data:A.TerminalData B r) (input:NativeInputs A r) (j:ℕ) (large:5<=j) (J e:K[X])
 (Jn:J≠0) (en:e≠0) (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (hpower:uADC data j)
 (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
 {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 PointEven76 ((2^j:ℕ):ℤ) (ucY D x) (uem D x) (udQ D x)
   n.determinantRoot (2*n.terminalDenominator+n.finalSource) n.finalSource
   (n.secondNumerator-n.firstDirection) n.leading (uf0 j J x)
   (if 0<n.secondNumerator then n.finalSource else 0) n.secondNumerator n.firstCoefficient:=by
 intro n
 let H : ℤ := ((2^j:ℕ):ℤ)
 obtain ⟨_,ai,av⟩:=atSite.site_values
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
    ord x (ext (planeMap (A.secondG B)))-((2^j:ℕ):ℤ)*(ord x (ext (planeMap (A.secondG B)))/((2^j:ℕ):ℤ) % 2)
  have hd':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
  rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
 have km:(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))%(H/2)=0:=by
  have h:H∣2*(n.secondDenominator+n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)):=hpower x m pr
  let h₂ : ℤ := ((2^(j-1):ℕ):ℤ)
  have jp : j-1+1=j := by omega
  have hfactor : H = 2*h₂ := by
   dsimp only [H,h₂]
   rw [<- jp, pow_succ]
   push_cast
   ring
  have hhalf : H/2 = h₂ := by rw [hfactor]; omega
  rw [hhalf]
  obtain ⟨v,hv⟩ := h
  obtain ⟨u,hu⟩ := hzdiv
  rw [hfactor] at hv hu
  apply Int.dvd_iff_emod_eq_zero.mp
  refine ⟨v-2*u,?_⟩
  have heq : 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)) = 2*(h₂*(v-2*u)) := by
   linear_combination hv - 2*hu
  omega
 rw[ai,av]
 have one:=uAjE (D:=D) x
 rw[ai] at one
 have one0:0<=uem D x:=by unfold uem;split<;>decide
 have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.cap input.primitive x
 rw[ai,av] at hs
 have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite 1 1 pr
 have ticket:=data.utH input.p2 input.q2 input.r2 1 1 x atSite pr input.bn input.qn direct
 rw[map_one,map_one,ord_one] at ticket
 have pl:=free53 pr hs ticket
 have gap : n.secondNumerator=0\/H<=n.secondNumerator := by
  rcases hg.2.2.2.2.2.1 with h | h
  .exact .inl (le_antisymm h pr.second_numerator_nonneg)
  .exact .inr h
 have Hlarge : 32<=H := by
  have h : 32<=(2^j:ℕ) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) large
  dsimp only [H]
  exact_mod_cast h
 refine uC7Q76 pl one0 one Hlarge gap pr.second_numerator_nonneg
   (Int.dvd_iff_emod_eq_zero.mp hGdiv) hc km pr.uiX ?_ ?_ ?_
 .have h₁:=pr.cross_polynomial_nonneg
  have h₂:=pr.D_eq
  have h₃:=pr.second_factor
  omega
 .have h₁:=pr.first_source_simple
  have h₂:=pr.middle_lower
  have h₃:=pr.first_factor
  omega
 have h₁:=pr.second_source_simple
 have h₂:=pr.second_factor
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
