import ProximityPrize.SubmissionLower.EntryMotion
import ProximityPrize.SubmissionLower.EntryStripTail
import ProximityPrize.SubmissionLower.EntryMinorTable
import ProximityPrize.SubmissionLower.EntryFresh
import ProximityPrize.SubmissionLower.EntryStripEight
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
noncomputable section
namespace Aster71
set_option linter.all false
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
section
variable{R:MvPolynomial Coord E}{c:ℚ}
theorem JetData.broad_toInvariant[CharP E p][Infinite E]
  (h:JetData f ι u d j T 3 n)(hs:Speeds B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hp:26000<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤292)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤292)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0)
  (ht:Heavy B P T j s v l ((r.c+1:ℚ)/l) r.surface):
  MidInvariant P T basis ι u d j n r B l s v Q:=by
 have h₁:(scalarMotion d Q).Small B.S s:=by rw[hs.first];exact hQ.first hs.ordinary hb
 have h₂:(scalarMotion d Q).Small B.T v:=by rw[hs.second];exact hQ.second hw
 have hv (z:K) (hz:z∈T):(scalarMotion d Q).Regular d (j z):=
  (h.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact ht.sites z hz Q hH) (ha z hz)
 exact⟨ht,h,hH,hH',hv,h₁,h₂,ht.coupled_implies_tangent hs hp ((by decide:49000≤49584).trans hr.bounds.2.2.2.2.2.1)
  hQ (Motion.controlled h₁ h₂ hv) hH hH' bmax hR hR' hR'' haux,
  ht.mid_singular hr hn h hv rfl h₁ h₂⟩
end
section
theorem JetData.broad_strong[CharP E p][Infinite E]
  (h:JetData f ι u d j T 3 n)(hs:Speeds B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hn':2*r.beta≤n)
  (hl:l≤r.c)(hp:26000<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hi:3∈Q.vars)(bmax:b≤292)(hq:Prime Q)
  (haux:∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (j z) F=0)
  (hex:∀P,Q∈P→ ∀S⊆T, ∀F,Derived d Q F →
   MidInvariant P S basis ι u d j n r B l s v F→False):
  RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 2 (7729500000/(l:ℚ)^2):=by
 intro P hP hprime hdim
 let U:=incident P T j
 let C:=(r.c+1:ℚ)/l
 let A:=C*((r.surface:ℚ)/l)
 let M:=coeff (B.chart E) P 2
 have hm:0≤M:=coeff_nonneg hdim.le
 have hC:0≤C:=by unfold C;positivity
 have hU:U⊆T:=incident_sub
 have hv (z:K) (hz:z∈U):j z∈zeroLocus E P:=(mem_incident.mp hz).2
 have hj:=h.sub hU (le_refl 3)
 have hc:=((hj.mid_curve hQ hi (by omega:b<p) hs hb hw hr hn' hl).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self Q)
 rw[←load_incident]
 by_cases hh:Cap (load P U j (fun _=>1)) 2 (A*M)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.scalar_direct hm)
 have he:Heavy B P U j s v l C r.surface:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,hh⟩
 have hR:49584≤r.surface:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,a,hf,hf',hder,hmem,hunk⟩:=
  he.full hs hj.aligned (by omega) hQ hi (by omega:b<p) hbase
 let S:=U.filter (fun z=>eval (j z) (pderiv 3 F)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hwt:2*(a-3)+1≤v:=by omega
 have ha:Cap (load P S j (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':Heavy B P S j s v l C r.surface:=
   ⟨hprime,hdim,fun z hz=>hv z (hS hz),hs.pos,hs.horizontal,hs.vertical,
    hC,hc.sub hS,h'⟩
  obtain⟨G,hg,hg',hg''⟩:=haux
  apply hex P hbase S (Subset.trans hS hU) F hder
  exact(hj.sub hS (le_refl 3)).broad_toInvariant hs hr hn hp hf hb hwt
   (fun z hz=>(mem_filter.mp hz).2) hmem hunk bmax hbase hq (hQ.ordinary.trans bmax)
   ⟨G,hg,hg',fun z hz=>hg'' z (hU (hS hz))⟩ he'
 have ht:=hc.discard (d:=2) hC Dp le_rfl hprime hdim hunk
  (hf.allowed hs hb hwt) (a:=A) ha
 exact cap_mono ht (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.scalar_end hm)
end
end
section
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀ b₀:ℕ}
 [Infinite E]

theorem JetData.broad_solid[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hs:Speeds B₀ l s v₀)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hQ:Law R 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)
  (hi:3∈R.vars)(bmax:b₀≤292)(hq:Prime R)
  (hR:PolyBox k h₀ R)(h₀':h₀≤1100000000)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧ShortEq k F ∧
   ∀z∈T,eval (j₀ z) F=0):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7729500000/(l:ℚ)^2):=by
 obtain⟨F,hF,hF',hS,hFs⟩:=haux
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 refine h.broad_strong hs hr (by omega) (by omega) (by omega) (p:=2130706433)
  Dp hQ hb hw hi bmax hq ⟨F,hF,hF',hFs⟩ ?_
 intro P hP T' hT R' hder he
 have hmem:F∈P:=he.heavy.contains (hs.ordinary_charge F)
  (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hFs _ (hT hz)))
 refine he.closed hι hd hchar hr hn hn' hs.index hl h3 hs.second ?_ hs.vertical
  (hder.coupled_short hd hR h₀' (hQ.ordinary.trans bmax))
  (chart_two hP (hR.coupled_short h₀' (hQ.ordinary.trans bmax)) hq hF hmem (Or.inl hS))
 · intro i
   rwa[hs.first,mul_one]
end

section
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
namespace DeepBand
variable(h:DeepBand B₀ R b₀ u₀ s v₀ l)
include h

theorem broad_solid(hr:r.Valid b.d)
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hR:PolyBox k m R)(hm:m≤1100000000)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧ShortEq k F ∧
   ∀z∈T,eval (j₀ z) F=0):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7729500000/(l:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hp.inclusion
 have hn:=hp.length
 have hx:=hr.bounds.2.2.1
 exact hj.broad_solid h.speed hι hp.deriv hp.char hr
  (by omega) hp.upper h.scale h.multiple (h.speed.vertical.trans h.room.flat.le)
  h.law h.deg h.indexSpeed h.active h.small h.prime hR hm haux
end DeepBand
end Census
end
end
end Aster71
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{b u i n r t z B c:ℕ}
def broadCover(r t z B u n:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (B< i)
 | i,D::Ds=>decide (D.lo≤ i∧deepWindowI D u r t z n 7729500000) &&
   broadCover r t z B u n (D.hi+1) Ds

theorem broadCover.sound{R:List Window}
  (ht:broadCover r t z B u n i R=true)(hi:i≤b)
  (hb:b≤B)(hu:3≤u):
  DeepLicensed 144500 63000 b u r t z n 7729500000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[broadCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[broadCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.hi with he|he
  · exact hg.sound hu (hl.trans hi) he
  exact ih hn he


def broadGrid(r t z c B:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (14< i)
 | i,R::Rs=>decide (coupledLight 151 i r t z) && broadCover r t z B i (c*i*1000000000000) 151 R && broadGrid r t z c B (i+1) Rs

theorem broadGrid.sound{R:List (List Window)}(ht:broadGrid r t z c B i R=true)
  (hi:i≤u)(hb:b≤B)(hu:9≤u)(hu':u≤14)(hl:151≤b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum ∧
  DeepLicensed 144500 63000 b u r t z (c*u*1000000000000) 7729500000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[broadGrid,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[broadGrid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact⟨ht.1.1.sound hl,broadCover.sound ht.1.2 hl hb (by omega)⟩
  exact ih ht.2 hlt


def broadRows0:List (List Window):=[
[⟨151,221,6000,8800,11998991520,1,1⟩,⟨222,292,8840,11640,13905652551,1,1⟩],
[⟨151,221,6000,8800,13508420607,1,1⟩,⟨222,292,8840,11640,15690268969,1,1⟩],
[⟨151,221,6000,8800,15053768849,1,1⟩,⟨222,292,8840,11640,17528403625,1,1⟩],
[⟨151,221,6000,8800,16638507004,1,1⟩,⟨222,257,8840,10240,18085171602,1,1⟩,⟨258,292,10280,11640,19425064567,1,1⟩],
[⟨151,186,6000,7400,16604357276,1,1⟩,⟨187,221,7440,8800,18265901246,1,1⟩,⟨222,257,8840,10240,19882705955,1,1⟩,⟨258,275,10280,10960,20662872634,1,1⟩,⟨276,292,11000,11640,21384915741,1,1⟩],
[⟨151,186,6000,7400,18097822045,1,1⟩,⟨187,221,7440,8800,19939018436,1,1⟩,⟨222,257,8840,10240,21736755789,1,1⟩,⟨258,275,10280,10960,22606322063,1,1⟩,⟨276,284,11000,11320,23034755675,1,1⟩,⟨285,288,11360,11480,23223898537,1,1⟩,⟨289,292,11520,11640,23412285497,1,1⟩]]

set_option maxHeartbeats 30000000 in
theorem broadReady0:broadGrid 0 0 25 2069 292 9 broadRows0=true:=by decide+kernel

def broadRows1:List (List Window):=[
[⟨151,218,6000,8680,11442084631,1,1⟩,⟨219,286,8720,11400,13217599400,1,1⟩],
[⟨151,218,6000,8680,12888364149,1,1⟩,⟨219,286,8720,11400,14923083857,1,1⟩],
[⟨151,218,6000,8680,14371162730,1,1⟩,⟨219,286,8720,11400,16682398947,1,1⟩],
[⟨151,218,6000,8680,15893968627,1,1⟩,⟨219,286,8720,11400,18500513954,1,1⟩],
[⟨151,218,6000,8680,17460054661,1,1⟩,⟨219,252,8720,10040,18952508033,1,1⟩,⟨253,286,10080,11400,20382040398,1,1⟩],
[⟨151,218,6000,8680,19072483671,1,1⟩,⟨219,252,8720,10040,20734413578,1,1⟩,⟨253,269,10080,10720,21540046601,1,1⟩,⟨270,286,10760,11400,22331241609,1,1⟩]]

set_option maxHeartbeats 30000000 in
theorem broadReady1:broadGrid 6 3 16 1900 286 9 broadRows1=true:=by decide+kernel

def broadRows2:List (List Window):=[
[⟨151,219,6000,8720,10950522535,1,1⟩,⟨220,288,8760,11480,12677220274,1,1⟩],
[⟨151,219,6000,8720,12344891599,1,1⟩,⟨220,288,8760,11480,14328380678,1,1⟩],
[⟨151,219,6000,8720,13777572354,1,1⟩,⟨220,288,8760,11480,16036147969,1,1⟩],
[⟨151,219,6000,8720,15252164787,1,1⟩,⟨220,254,8760,10120,16576051791,1,1⟩,⟨255,288,10160,11480,17805633566,1,1⟩],
[⟨151,219,6000,8720,16772031418,1,1⟩,⟨220,254,8760,10120,18257389521,1,1⟩,⟨255,271,10160,10800,18955887939,1,1⟩,⟨272,288,10840,11480,19641552701,1,1⟩],
[⟨151,185,6000,7360,16651449125,1,1⟩,⟨186,219,7400,8720,18340303360,1,1⟩,⟨220,254,8760,10120,19998233884,1,1⟩,⟨255,271,10160,10800,20779831766,1,1⟩,⟨272,280,10840,11160,21188186026,1,1⟩,⟨281,288,11200,11480,21548236611,1,1⟩]]

set_option maxHeartbeats 30000000 in
theorem broadReady2:broadGrid 4 4 25 1722 288 9 broadRows2=true:=by decide+kernel

def broadRows3:List (List Window):=[
[⟨151,221,6000,8800,10348185769,1,1⟩,⟨222,292,8840,11640,12026804092,1,1⟩],
[⟨151,221,6000,8800,11680514167,1,1⟩,⟨222,292,8840,11640,13615604220,1,1⟩],
[⟨151,221,6000,8800,13053830222,1,1⟩,⟨222,292,8840,11640,15265258218,1,1⟩],
[⟨151,221,6000,8800,14471890285,1,1⟩,⟨222,257,8840,10240,15771217385,1,1⟩,⟨258,292,10280,11640,16981077727,1,1⟩],
[⟨151,221,6000,8800,15938178804,1,1⟩,⟨222,257,8840,10240,17400975437,1,1⟩,⟨258,275,10280,10960,18109970540,1,1⟩,⟨276,292,11000,11640,18767918093,1,1⟩],
[⟨151,186,6000,7400,15789365738,1,1⟩,⟨187,221,7440,8800,17455915975,1,1⟩,⟨222,257,8840,10240,19094103385,1,1⟩,⟨258,275,10280,10960,19890220508,1,1⟩,⟨276,284,11000,11320,20283329732,1,1⟩,⟨285,292,11360,11640,20630195898,1,1⟩]]

set_option maxHeartbeats 30000000 in
theorem broadReady3:broadGrid 8 7 25 1510 292 9 broadRows3=true:=by decide+kernel

def broadRows4:List (List Window):=[
[⟨151,212,6000,8440,9607579398,1,1⟩,⟨213,274,8480,10920,11040250885,1,1⟩],
[⟨151,212,6000,8440,10852061244,1,1⟩,⟨213,274,8480,10920,12506126675,1,1⟩],
[⟨151,212,6000,8440,12136986910,1,1⟩,⟨213,274,8480,10920,14030154527,1,1⟩],
[⟨151,212,6000,8440,13466002194,1,1⟩,⟨213,243,8480,9680,14562535039,1,1⟩,⟨244,274,9720,10920,15617334316,1,1⟩],
[⟨151,212,6000,8440,14842474703,1,1⟩,⟨213,243,8480,9680,16078880386,1,1⟩,⟨244,259,9720,10320,16699584557,1,1⟩,⟨260,274,10360,10920,17272219275,1,1⟩],
[⟨151,212,6000,8440,16269502419,1,1⟩,⟨213,243,8480,9680,17656226833,1,1⟩,⟨244,259,9720,10320,18354116677,1,1⟩,⟨260,267,10360,10640,18699094986,1,1⟩,⟨268,274,10680,10920,18998934726,1,1⟩]]

set_option maxHeartbeats 30000000 in
theorem broadReady4:broadGrid 18 7 25 1350 274 9 broadRows4=true:=by decide+kernel
end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
private theorem small_pair_wide{n m:ℕ}(hb:n≤146)(hu:m≤7):
  mid_discard n m≤1350*(2*(m:ℚ))*1000000000000:=by
 have hv:(vRate m:ℚ)≤9:=by
  exact_mod_cast (show vRate m≤9 by unfold vRate;omega)
 have hr:(originRate n m:ℚ)≤5840:=by
  exact_mod_cast (show originRate n m≤5840 by unfold originRate vRate;omega)
 have hm:(m:ℚ)≤7:=by exact_mod_cast hu
 have hn:(n:ℚ)≤146:=by exact_mod_cast hb
 have hw:(0:ℚ)≤ m:=Nat.cast_nonneg _
 have hp:6*(m:ℚ)*n+6*m*n-11*m*m≤12*146*m:=by
  nlinarith [mul_nonneg hw (sub_nonneg.mpr hn)]
 have hs:12*(m:ℚ)*m≤12*m*7:=by gcongr
 unfold mid_discard mid_slice costM
 dsimp only
 calc
  _≤117768^2/720*((vRate m:ℚ)*(20*vRate m*(12*146*(m:ℚ)) +
     12*m*m*originRate n m)):=by
   gcongr
  _≤117768^2/720*(9*(20*9*(12*146*(m:ℚ))+12*m*7*5840)):=by
   gcongr<;>first | assumption | positivity | linarith | nlinarith
  _≤_:=by linarith

open Aster71.Factors

theorem Leading.wide_access(a:Leading ρ f E F H c)(g:MidConcrete k f jets)
  (hc:1350≤c)(hb:H.totalDegree≤292)(hu:Raw.index H≤14):
  Accessible (Ideal.span {toE H}):=by
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have h:=a.incidence
 have hd:=active_partial ((h.degree.le.trans a.degree).trans_lt
  (by decide:292<2130706433)) a.active
 refine Accessible.of_map (L:=L) h.prime ?_ hd
 by_contra hn
 obtain⟨P,hP,hp⟩:=first_factor (L:=L) h.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,nd⟩:=paired h.toTypeCap ht hp hn
 have hg:Full f (extended L jets) P P.totalDegree (idx P) (hits f jets H):=
  ⟨⟨ht,h.inside,h.nonempty,fun x hx=>through h.prime hP hp (h.vanishes x hx)⟩,
   Factors.active h.prime hP hp hd,by omega⟩
 obtain⟨D,hD⟩:=extend_jets L g.jets
 let g':MidSetup f (extended L jets):=
  ⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩
 have fee:=hg.mid_intersection g' (flat_mem.mpr ⟨hQ.degree.le,hQ.index.le⟩) nd
  (fun z hz=>through h.prime hQ.prime hq (h.vanishes z hz))
 have total:=fee.trans (small_pair_wide (n:=P.totalDegree) (m:=idx P) (by omega) (by omega))
 apply a.many.not_ge
 refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hu'))
 exact_mod_cast total




def stripWideFloor(r t:ℕ):=if t=3 then 1900 else stripEightFloor r t

theorem stripRecord.wide_price(h:stripRecord r t j z n):
  stripEightFloor r t≤ stripWideFloor r t ∧
   n+292+stripWideFloor r t*(128-t)*1000000000000<264940000000000000:=by
 unfold stripWideFloor
 split
 · rename_i ht
   obtain⟨x,y,he,_,_,_,_,_,hcost,_⟩:=h
   have hy:y=0:=by omega
   exact⟨by rw[ht];simp[stripEightFloor,stripFloor],by omega⟩
 exact⟨le_rfl,h.eight_price.2⟩

private theorem StripPool.wide_block(p:StripPool ρ f E F D j z)(g:MidConcrete k f jets)
  (a:Leading ρ f E F H c)(e:Excess f jets F D H (fee c))(hc:1350≤c)
  (h₅:9≤Raw.index H)(hu:Raw.index H≤14)(hb:151≤H.totalDegree)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)(hz:z≤l)
  (hn:H.totalDegree≤n)(lo:m≤c)(hm:1350≤ m)
  {R:List (List Window)}(hw:broadGrid r t l m n 9 R=true):False:=by
 have h:=e.incidence
 have hd:=active_partial ((h.degree.le.trans a.degree).trans_lt
  (by decide:292<2130706433)) a.active
 have hc':m*Raw.index H*1000000000000≤(sites f jets D H).card:=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lo)).trans e.large.le
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hc'
 obtain⟨cheap,bound⟩:=broadGrid.sound hw h₅ hn h₅ hu hb
 have hnz:∀x∈sites f jets D H,eval (jets x) (toE D)≠0:=
  fun _ hx=>(site_mem.mp hx).1.2
 have hp:=p.prior.narrow le_rfl le_rfl hr ht hz
 have hx:=g.supply'.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap hd (h.coprime hnz) Dp cheap
 have fee:(0:ℚ)<7729500000:=by norm_num
 refine DeepLicensed.deny bound g.supply hp
  h.toTypeCap a.active hd (a.wide_access g hc a.degree hu) fee
  (hS.trans h.inside) hs (card_pos.mp ?_)
  (fun x hx=>(site_mem.mp (hS hx)).1.2) (fun x hx=>h.vanishes x (hS hx)) ?_
 · rw[hs]
   exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) Dp
 intro B l hb' e ho hw'
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 refine hb'.mid_scene g.rates Dp hj ho hw' fee.le ?_
 exact hb'.broad_solid g.rates g.properties hj a.box le_rfl
  ⟨V,hV,hdeg.trans Dp,hsf,hv⟩

theorem StripPool.wide(p:StripPool ρ f E F D j z)(g:MidConcrete k f jets)
  (s:RawSeed ρ f F)(a:Leading ρ f E F H c)(e:Excess f jets F D H (fee c))
  (h₅:9≤Raw.index H)(hu:Raw.index H≤14)
  (hc:c=stripWideFloor D.totalDegree (Raw.index D)):H.totalDegree≤150:=by
 have low:1350≤c:=by
  rw[hc]
  exact p.ledger.price.1.trans (p.ledger.eight_price.1.trans p.ledger.wide_price.1)
 have total:=(degree_factor s.ne e.joint).trans s.degree
 have hd:=ne_zero_of_dvd_ne_zero s.ne p.divides
 rw[totalDegree_mul_of_isDomain hd e.prime.ne_zero] at total
 obtain⟨x,y,he,_,hr,_,hx,hz,_,_,hz',_,_⟩:=p.ledger
 have htop:Raw.index D≤D.totalDegree:=by omega
 have h₃:Raw.index D=3→6≤D.totalDegree∧z≤16:=by
  interval_cases x<;>omega
 have hh:Raw.index D=0∨Raw.index D=3∨4≤Raw.index D:=by omega
 have h₇:7≤Raw.index D→8≤D.totalDegree:=by omega
 clear he hr hx hz'
 by_contra! high
 rcases hh with h0|ht|ht
 · exact p.wide_block g a e low h₅ hu high (r:=0) (t:=0) (l:=25) (n:=292) (m:=2069)
    (by omega) (by omega) hz a.degree (by rw[hc,h0];simp[stripWideFloor,stripEightFloor,stripFloor])
    Dp broadReady0
 · have hh':=h₃ ht
   exact p.wide_block g a e low h₅ hu high (r:=6) (t:=3) (l:=16) (n:=286) (m:=1900)
    hh'.1 ht.ge hh'.2 (by omega) (by rw[hc,ht];simp[stripWideFloor,stripEightFloor,stripFloor])
    Dp broadReady1
 by_cases hs:Raw.index D≤6
 · exact p.wide_block g a e low h₅ hu high (r:=4) (t:=4) (l:=25) (n:=288) (m:=1722)
    (by omega) ht hz (by omega)
    (by rw[hc];unfold stripWideFloor stripEightFloor stripFloor;split_ifs<;>omega)
    Dp broadReady2
 by_cases hr:D.totalDegree≤17
 · exact p.wide_block g a e low h₅ hu high (r:=8) (t:=7) (l:=25) (n:=292) (m:=1510)
    (h₇ (by omega)) (by omega) hz a.degree
    (by rw[hc];unfold stripWideFloor stripEightFloor;split_ifs<;>omega)
    Dp broadReady3
 exact p.wide_block g a e low h₅ hu high (r:=18) (t:=7) (l:=25) (n:=274) (m:=1350)
  (by omega) (by omega) hz (by omega) low Dp broadReady4



end Aster71.Contact.Entry
end
