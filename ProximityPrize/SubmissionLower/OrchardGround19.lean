import ProximityPrize.SubmissionLower.BoxAvailable19
import ProximityPrize.SubmissionLower.LinearFlexLaunch19
import ProximityPrize.SubmissionLower.OrchardScene19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:bon}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:aeH E J}
local notation "ν" => algebraMap (Polynomial k) E
open abk.agR bn6 adI.hI3 aae aeP adI.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open adI ProximityPrize.Benchmark abk.asb adI.nFt
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
theorem context(base:bGa k f j):
  ∃ρ:K →+* k,Context base.basis ρ base.ι base.d j f.aaR primeK base.rate ∧
   2*base.rate.beta≤primeK:=by
 obtain⟨ρ,hρ⟩:=base.properties.inclusion
 have h:=base.afn.aay
 refine⟨ρ,⟨base.afc (Subset.refl _),hρ,base.properties.deriv,base.properties.char,
  base.afn,by omega,le_rfl,base.afn.af6⟩,by omega⟩
variable[CharP k primeK][Infinite k]
theorem nLm(hd:afS k d)
  (h:∃R,nLi ρ f n v m L R):
  ∃R:Polynomial (ahI k),R≠0∧agv R≤n∧index R≤v∧vertical R≤L ∧
   Origin d f.aaR (ajD E ρ f) (R.map toE) n v m:=by
 obtain⟨R,h⟩:=h
 refine⟨R,h.akE,dWZ.mpr ?_,nKT.mpr ?_,
  bpb.mpr h.altitude,h.origin hd⟩
 · intro i hi
   obtain⟨ha,_,hb⟩:=h.fit i hi
   obtain⟨ht,_⟩:=aF7.mp hb
   omega
 intro i hi
 obtain⟨_,ha,hb⟩:=h.fit i hi
 obtain⟨_,ht⟩:=aF7.mp hb
 omega
theorem abd(ρ:K →+* k)(fit:adI.ajh f 132167)
  (hd:afS k d):∃P,Data k d (ajD E ρ f) f.aaR P:=by
 obtain⟨P,hP⟩:=Triple.dQw (nLm hd (nLl ρ f fit))
 exact⟨P,nLm hd (nLj ρ f fit),nLm hd (nLk ρ f fit),
  hP,m3T ρ f fit E⟩
end aaa.bo9
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:bon}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L H:Poly E}{e:K→ℕ}{α:ℚ}{T₀:Finset K}
local notation "ν" => algebraMap (Polynomial k) E
open aae abk.agR
theorem aae.TypeCap.dOF(h:TypeCap H b₀ w₀):
  Law H 3 b₀ w₀:=
 ⟨h.degree.le,agS.mp h.index.le,fun i _=>by omega⟩
theorem af0.dOI(he:af0 B₀ l s v₀)(hl:3≤l):B₀.Standard:=
 ⟨he.first,he.second,
  hl.trans ((Nat.le_mul_of_pos_right l he.agv).trans he.horizontal),
  hl.trans ((Nat.le_mul_of_pos_right l he.index).trans he.vertical)⟩
theorem aae.TypeCap.dOE(h:TypeCap H b₀ w₀)
  (hi:pderiv 3 H≠0):3∈H.vars:=by
 by_contra h
 exact hi (pderiv_eq_zero_of_notMem_vars h)
/-- Complete a scene from its fixed surface estimate. No condition of the
form 20 ∣ S is needed to use the velocity s = S/20. -/
theorem afR.dOG
  {x:E}(hjet:afR f ι x d j₀ T₀ 3 n)(he:af0 B₀ l s v₀)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)(hl₀:3≤l)
  (hH:TypeCap H b₀ w₀)(hi:pderiv 3 H≠0)(hb:b₀<2130706433)
  (hs:2*(b₀-1)≤ s)(hv:2*(w₀-3)+1≤v₀)
  (hsub:T⊆T₀)(ho:∀z∈T,H∈afE (j₀ z) (e z))(hw:0 < ∑z∈T,e z)
  (ha:0≤α)
  (hfix:aeR (B₀.aeX E) (Ideal.span {H}) T j₀ (fun _=>1) 2 α):
  B₀.aeS H T j₀ e α ((118040:ℚ)/l):=by
 have hc:r.c+1≤118040:=by have:=hr.anE;omega
 refine⟨hH.prime,he.dOI hl₀,ho,hw,hfix,?_,ha,by positivity⟩
 exact((hjet.sub hsub (le_refl 3)).boq hH.dOF (hH.dOE hi)
  hb he hs hv hr hn hl).mono
  (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
/-- Direct surface estimate when the chart covers the initial motion. -/
theorem afR.dOH
  {x:E}(hjet:afR f ι x d j₀ T₀ 3 n)(he:af0 B₀ l s v₀)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)(hl₀:3≤l)
  (hH:TypeCap H b₀ w₀)(hi:pderiv 3 H≠0)(hb:b₀<2130706433)
  (hs:2*(b₀-1)≤ s)(hv:2*(w₀-3)+1≤v₀)
  (hsub:T⊆T₀)(ho:∀z∈T,H∈afE (j₀ z) (e z))(hw:0 < ∑z∈T,e z):
  B₀.aeS H T j₀ e ((118040:ℚ)^2/(l:ℚ)^2) ((118040:ℚ)/l):=by
 refine hjet.dOG he hr hn hl hl₀ hH hi hb hs hv hsub ho hw (by positivity) ?_
 have hcur:aeR (B₀.aeX E) (Ideal.span {H}) T j₀ (fun _=>1) 1
   (↑(r.c+1:ℕ)/(l:ℚ)):=by
  simpa using (hjet.sub hsub (le_refl 3)).boq hH.dOF (hH.dOE hi)
   hb he hs hv hr hn hl
 refine(hcur.agK (by omega) he.pos).mono ?_
 have hc:(r.c:ℚ)+2≤118040:=by
  exact_mod_cast (show r.c+2≤118040 by have:=hr.anE;omega)
 rw[Nat.cast_add,Nat.cast_one,pow_two,pow_two,div_mul_div_comm]
 exact div_le_div_of_nonneg_right
  (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) (by positivity)
/-- The graph construction may be invoked on any incident subset of the
original sample and in any chart satisfying the speed and cost conditions. -/
def boo.boP.ceY(k:Type)[Field k][Algebra (Polynomial k) E]
  (T:Finset K)(j:K→ Coord→E)(d:Derivation ℤ E E)(r:bon):Prop:=
 ∀{S:Finset K} {G:Ideal (Poly E)},S⊆T→G.IsPrime→dim G=2 →
  (∀z∈S,j z∈zeroLocus E G) →
  (∀U:Poly E,Prime U→ ∃V∈G,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   abo Fin.val 235 V∧aeU k V)→ boo.boP.dOD k G S j d r
end aaa
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open abk.Protocol
variable{T:Finset K}{j₀:K→J→E}{G:Ideal (Poly E)}
 {k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]{p:bon}{f:ℕ}
open aaa.adI.Mix.Profile
/-- The last fallback uses the regular graph's own numerator relation. -/
theorem dPf(rules:dOD k₀ G T j₀ d p)
  (sep:boR k₀ G 97 51)(hs:af0 B l s v)
  (hf:dPg s v f 192 97 3840504244):Bound B G T j₀ l f:=by
 obtain⟨D,hd,ha,hb⟩:=dPd (s:=192) (v:=97) Dp Dp
   Dp Dp
 have h:=rules.law hd (by unfold boO;decide+kernel:boO 3840504244 269)
   sep (by unfold ajh;decide)
 exact Bound.scale (h (aai.dOB hd.boX Dp Dp)) rules.dimension
  hs hd.boX ha hb hf
theorem dPe(rules:dOD k₀ G T j₀ d p)
  (batch:c2Q k₀ G T j₀ d)
  (hs:af0 B l s v)(hf:500*97≤1*s*δ)(hw:500*50≤1*v*δ)
  (hcase:(500*(s/2+1)≤ s*δ∧500*((v+1)/2+3)≤v*δ) ∨
   dPg s v f 192 97 3840504244)
  (pay:boQ B G T j₀ l s v f δ d p):Bound B G T j₀ l f:=by
 rcases hcase with ⟨h₁,h₂⟩|hscale
 · exact pay (aai.dOB hs h₁ h₂)
 rcases batch.one with hlive|hdead
 · exact pay (hlive _ _ _ _ _ _ hs hf hw)
 exact dPf rules hdead hs hscale
theorem dPh(rules:dOD k₀ G T j₀ d p)
  (batch:c2Q k₀ G T j₀ d)
  (hs:af0 B l s v)(hf:500*141≤2*s*δ)(hw:500*74≤2*v*δ)
  (hscale:dPg s v f 282 151 2993578986)
  (pay:boQ B G T j₀ l s v f δ d p):Bound B G T j₀ l f:=by
 rcases batch.two with hlive|hdead
 · exact pay (hlive _ _ _ _ _ _ hs hf hw)
 obtain⟨D,hd,ha,hb⟩:=dPd (s:=282) (v:=151) Dp Dp
   Dp Dp
 have h:=rules.law hd (by unfold boO;decide+kernel:boO 2993578986 172)
   hdead (by unfold ajh;decide)
 refine Bound.scale (dPe rules batch hd.boX Dp Dp ?_ h)
  rules.dimension hs hd.boX ha hb hscale
 exact Or.inr (by unfold dPg;decide+kernel)
theorem dPi(rules:dOD k₀ G T j₀ d p)
  (batch:c2Q k₀ G T j₀ d)
  (hs:af0 B l s v)(hf:500*184≤3*s*δ)(hw:500*94≤3*v*δ)
  (hscale:dPg s v f 366 185 2364933434)
  (pay:boQ B G T j₀ l s v f δ d p):Bound B G T j₀ l f:=by
 rcases batch.three with hlive|hdead
 · exact pay (hlive _ _ _ _ _ _ hs hf hw)
 obtain⟨D,hd,ha,hb⟩:=dPd (s:=366) (v:=185) Dp Dp
   Dp Dp
 have h:=rules.law hd (by unfold boO;decide+kernel:boO 2364933434 100)
   hdead (by unfold ajh;decide)
 refine Bound.scale (dPh rules batch hd.boX Dp Dp ?_ h)
  rules.dimension hs hd.boX ha hb hscale
 unfold dPg
 decide+kernel
end aaa.boo.boP
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
noncomputable section
namespace aaa.boo.boP
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:boj E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open abk.Protocol
variable{T:Finset K}{j₀:K→J→E}{G:Ideal (Poly E)}
 {k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]{p:bon}{f:ℕ}
open aaa.adI.Mix.Profile
/-- Direct graph pricing with automatic changes of chart for each possible
loss of the W variable.  The initial case is allowed to use a driver
which is independent of the displayed separating equation. -/
theorem dOD.pay(rules:dOD k₀ G T j₀ d p)(batch:c2Q k₀ G T j₀ d)
  (rate:dPm s v f r δ)(hs:af0 B l s v)
  (pay:boQ B G T j₀ l s v f δ d p):Bound B G T j₀ l f:=by
 obtain⟨_,_,_,_,_,_,_,_,hcase⟩:=rate
 rcases hcase with ⟨rfl,_,hn,hw,hcase⟩|⟨rfl,hn,hw,hscale⟩|⟨rfl,hn,hw,hscale⟩
 · exact dPe rules batch hs hn hw hcase pay
 · exact dPh rules batch hs hn hw hscale pay
 exact dPi rules batch hs hn hw hscale pay
theorem dOD.self(rules:dOD k₀ G T j₀ d p)(batch:c2Q k₀ G T j₀ d)
  (rate:dPm s v f r δ)(hs:af0 B l s v)(hl:l≤22000)
  (h3:3∣l)(hsep:boR k₀ G n w)(hfit:ajh n w s v):
  Bound B G T j₀ l f:=by
 apply rules.pay batch rate hs
 obtain⟨h₁,h₂,h₃,h₄,_,hδ,hplain,hcharge,_⟩:=rate
 exact rules.law ⟨hs,hl,h3,by omega,h₂,h₄,h₃⟩ ⟨hplain,hcharge,hδ⟩ hsep hfit
end aaa.boo.boP
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:bon}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:boo.boj E}
local notation "ν" => algebraMap (Polynomial k) E
open bn6 boo.boP
variable{H:Poly E}{m N:ℕ}{c:ℚ}
open adI.Mix.Profile
open abk.agR adI bn8 aae aeP
variable{P:Polynomial (Poly E)}{T₀:Finset K}{q:ℕ}{e:K→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) ν
private theorem dPP(l:ℕ)(hc:r.c+1≤118093)(hg:118093*18002≤g):
  ((r.c+1:ℚ)/l)*((18000:ℕ)/(l:ℚ))+((r.c+1:ℚ)/l)*(2/l)≤(g:ℚ)/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤118093:=by exact_mod_cast hc
 have hh':(118093:ℚ)*18002≤g:=by exact_mod_cast hg
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,←add_div]
 exact div_le_div_of_nonneg_right (by push_cast;linarith) (by positivity)
/-- Fixed surface price on the original chart, including singular components.
The fallback laws are built from the full incident subset. -/
theorem afR.dPQ
  (hjet:afR f ι (ν Polynomial.X) d j₀ T₀ 3 n)
  (he:af0 B₀ l s v₀)(hd:afS k d)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)
  (aNJ:ceY k T₀ j₀ d r)(hl:l≤22000)(h3:3∣l)
  (rate:dPm s v₀ g q δ₁)
  (h₃:Triple k d T₀ j₀ P)
  (h₁:∃R:Polynomial (ahI k),
   R≠0∧bo9.agv R≤97∧bo9.index R≤50 ∧
   bo9.vertical R≤72*178286∧Origin d T₀ j₀ (R.map toE) 97 50 1)
  (h₂:∃R:Polynomial (ahI k),
   R≠0∧bo9.agv R≤141∧bo9.index R≤74 ∧
   bo9.vertical R≤105*178286-46108∧Origin d T₀ j₀ (R.map toE) 141 74 2)
  (hH:TypeCap H b₀ w₀)(hi:pderiv 3 H≠0)
  (hBox:ayJ k N H)(hN:N≤1100000000)
  (haux:dPO k T₀ j₀ 540 H)
  (hb:b₀≤316)(hw:w₀≤145)(hbs:2*(b₀-1)≤ s)(hwv:2*(w₀-3)+1≤v₀)
  (hsub:T⊆T₀):
  aeR (B₀.aeX E) (Ideal.span {H}) T j₀ (fun _=>1) 2 ((g:ℚ)/(l:ℚ)^2):=by
 have hc':=hr.aay.2.2.2.1
 have hc:r.c+1≤118093:=by have:=hr.anE;omega
 have hprice:=dPP l hc rate.2.2.2.2.2.2.1
 have hlaw:=hH.dOF
 have hi':=hH.dOE hi
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 intro G hG hp hdim
 rw[←agp]
 by_contra hex
 let W:=agn G T j₀
 have hW:W⊆T₀:=(show W⊆T from ago).trans hsub
 have hz (z:K) (hw:z∈W):j₀ z∈zeroLocus E G:=(agr.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:=(hj.boq hlaw hi' (by omega:b₀<2130706433) he hbs hwv hr hn
  (by omega)).restrict hG
 have hlevel:=rate.2.2.2.1
 obtain⟨F,inst,φ,δ,R,a,hφ,site,hR,hidx,hm,hsep,hRk,hother,-⟩:=
  hj.dPM he rate.2.1 (by omega) hp hdim hz (hG (Ideal.mem_span_singleton_self _))
   hH.prime hlaw hi' (by omega) hw hBox hN hV hVd hVw hVk (fun z hz=>hVz z (hW hz))
   hd hcur (by positivity) (by decide:5000≤18000) hprice hprice hex
 have hbatch:=(h₃.restrict hW).dPN site hd hφ.symm hW h₁ h₂
 have rules:=aNJ hW hp hdim hz hother
 exact hex (rules.self hbatch rate he hl h3 (n:=b₀) (w:=a) ⟨R,hR,hm,hsep,hRk⟩
  ⟨hb,by omega,hbs,by omega⟩)
theorem afR.dPR
  (hjet:afR f ι (ν Polynomial.X) d j₀ T₀ 3 n)
  (he:af0 B₀ l s v₀)(hd:afS k d)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)
  (aNJ:ceY k T₀ j₀ d r)(hl:l≤22000)(h3:3∣l)
  (rate:dPm s v₀ g q δ₁)
  (h₃:Triple k d T₀ j₀ P)
  (h₁:∃R:Polynomial (ahI k),
   R≠0∧bo9.agv R≤97∧bo9.index R≤50 ∧
   bo9.vertical R≤72*178286∧Origin d T₀ j₀ (R.map toE) 97 50 1)
  (h₂:∃R:Polynomial (ahI k),
   R≠0∧bo9.agv R≤141∧bo9.index R≤74 ∧
   bo9.vertical R≤105*178286-46108∧Origin d T₀ j₀ (R.map toE) 141 74 2)
  (hH:TypeCap H b₀ w₀)(hi:pderiv 3 H≠0)
  (hBox:ayJ k N H)(hN:N≤1100000000)
  (haux:dPO k T₀ j₀ 540 H)
  (hb:b₀≤316)(hw:w₀≤145)(hbs:2*(b₀-1)≤ s)(hwv:2*(w₀-3)+1≤v₀)
  (hsub:T⊆T₀)(ho:∀z∈T,H∈afE (j₀ z) (e z))(he':0 < ∑z∈T,e z):
  B₀.aeS H T j₀ e ((g:ℚ)/(l:ℚ)^2) ((118040:ℚ)/l):=by
 have hc:=hr.aay.2.2.2.1
 exact hjet.dOG he hr hn (by omega) (Nat.le_of_dvd he.pos h3)
  hH hi (by omega) hbs hwv hsub ho he' (by positivity)
  (hjet.dPQ he hd hr hn aNJ hl h3 rate h₃ h₁ h₂
   hH hi hBox hN haux hb hw hbs hwv hsub)
end aaa
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{ℓ N:ℕ}{f R ε μ σ:ℚ}{k:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}{I:Finset (MvPolynomial Coord E)}
namespace gjI
theorem ne2{z:ℕ}(h:B.aeS H S y e ((z:ℚ)/120^2) (354120/(120:ℚ))):
  B.aeS H S y e (fee*(z:ℚ)/(120:ℚ)^2) (fee*354069/(120:ℚ)):=by
 exact aCF h
  (div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) neZ) (by positivity))
  (by norm_num[fee])
theorem ne3{z:ℕ}(h:B.aeS H S y e ((z:ℚ)/120^2) (118040/(120:ℚ))):
  B.aeS H S y e (fee*(z:ℚ)/(120:ℚ)^2) (fee*118023/(120:ℚ)):=by
 exact aCF h
  (div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) neZ) (by positivity))
  (by norm_num[fee])
theorem ne4(h:B.aeS H S y e ((118040:ℚ)^2/120^2) (118040/(120:ℚ))):
  B.aeS H S y e (fee*((118023:ℚ)^2)/(120:ℚ)^2) (fee*118023/(120:ℚ)):=by
 exact aCF h (by norm_num[fee]) (by norm_num[fee])
theorem ne5(h:B.aeS H S y e ((7770000000:ℚ)/120^2) (118040/(120:ℚ))):
  B.aeS H S y e (fee*7766500000/(120:ℚ)^2) (fee*118023/(120:ℚ)):=by
 exact aCF h (by norm_num[fee]) (by norm_num[fee])
end gjI
end aaa.aeP
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:bon}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L H:Poly E}{e:K→ℕ}{α:ℚ}{T₀:Finset K}
local notation "ν" => algebraMap (Polynomial k) E
open aae abk.agR
open aeP
variable{N:ℕ}
/-- The solid estimate from one independent short equation on the subset. -/
theorem afR.dPU
  (hjet:afR f ι (ν Polynomial.X) d j₀ T₀ 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hH:TypeCap H b₀ w₀)(hi:pderiv 3 H≠0)
  (hBox:ayJ k N H)(hN:N≤1100000000)
  (hb:b₀≤251)(hbs:2*(b₀-1)≤ s)(hwv:2*(w₀-3)+1≤v₀)
  (haux:∃F,F∉Ideal.span {H}∧F.totalDegree≤7652∧aeU k F ∧
   ∀z∈T,eval (j₀ z) F=0)
  (hsub:T⊆T₀)(ho:∀z∈T,H∈afE (j₀ z) (e z))(hw:0 < ∑z∈T,e z):
  B₀.aeS H T j₀ e ((7770000000:ℚ)/(l:ℚ)^2) ((118040:ℚ)/l):=by
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.aay.2.2.2.1
 refine hjet.dOG he hr (by omega) (by omega) (Nat.le_of_dvd he.pos h3)
  hH hi (by omega) hbs hwv hsub ho hw (by positivity) ?_
 exact((hjet.sub hsub (le_refl 3)).dPS he hι hd hchar hr hn hn' hl h3 ha
  hH.dOF hbs hwv (hH.dOE hi) hb hH.prime hBox hN haux).mono
   (div_le_div_of_nonneg_right (by norm_num) (by positivity))
/-- Specialization to a pocket witness available on the full sample. -/
theorem afR.dPT
  (hjet:afR f ι (ν Polynomial.X) d j₀ T₀ 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hH:TypeCap H b₀ w₀)(hi:pderiv 3 H≠0)
  (hBox:ayJ k N H)(hN:N≤1100000000)
  (hb:b₀≤251)(hbs:2*(b₀-1)≤ s)(hwv:2*(w₀-3)+1≤v₀)
  (haux:dPO k T₀ j₀ 540 H)
  (hsub:T⊆T₀)(ho:∀z∈T,H∈afE (j₀ z) (e z))(hw:0 < ∑z∈T,e z):
  B₀.aeS H T j₀ e ((7770000000:ℚ)/(l:ℚ)^2) ((118040:ℚ)/l):=by
 obtain⟨V,hV,hVd,_,hVk,hVz⟩:=haux
 exact hjet.dPU he hι hd hchar hr hn hn' hl h3 ha hH hi hBox hN hb hbs hwv
  ⟨V,hV,hVd.trans (by decide),hVk,fun z hz=>hVz z (hsub hz)⟩ hsub ho hw
end aaa
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:bon}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:boo.boj E}
local notation "ν" => algebraMap (Polynomial k) E
theorem afR.dPb
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75541):
  boo.boP.ceY k T j₀ d r:=by
 intro S G hS hp hdim hz haux
 exact(hjet.sub hS (le_refl 3)).dPc hι hd hchar hr hn hn' hmax hp hdim hz haux
end aaa
end
end
section
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:bon}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:aeH E J}
local notation "ν" => algebraMap (Polynomial k) E
open abk.agR bn6 adI.hI3 aae aeP adI.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open adI ProximityPrize.Benchmark abk.asb adI.nFt
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open aaq
theorem measure(a u:ℕ)(hs:33*v≤ s)(hv:0<v):
  ∃B:Box J,gjP v B a u 120 (s:ℚ)∧af0 B 120 (s/20) v ∧
   120*v≤B.a:=by
 have hp:0<20*v:=by omega
 have hd:6*(20*v)≤6*s:=by omega
 have h₀:=standard hp hd
 refine⟨aox _ _ hp hd,⟨⟨h₀,?_,dvd_mul_right ..⟩,by decide,?_,?_⟩,
  ⟨h₀.first,h₀.second,by decide,by omega,hv,?_,?_⟩,?_⟩
 · change 6*(20*v)<6*s
   omega
 · change ((6*s:ℕ):ℚ)*20=120*↑s
   push_cast
   ring
 · change 6*(20*v)=120*v
   omega
 · change 120*(s/20)≤6*s
   omega
 · change 120*v≤6*(20*v)
   omega
 · change 120*v≤6*s
   omega
section
variable(c:Context b κ₀ ι d j T₀ n r)(hn:2*r.beta≤n)
  (data:Data k d j T₀ P)(sub:T⊆T₀)
  (hH:TypeCap H a u)(hd:pderiv 3 H≠0)
  (hBox:ayJ k L H)(hL:L≤1100000000)(aux:dPO k T₀ j 540 H)
include c hn sub hH hd
include data hBox hL aux in
theorem Context.global(ha:a≤335)(hu:u≤145)(pl:a5l P.natDegree s v z g m)
  (hp:gjV s v z):gWp H T j (20*s) v z 354069:=by
 obtain⟨B,hg,he,_,_⟩:=hp.measure
 refine⟨120,B,⟨hg.toRoom,hg.pos,hg.hor,hg.vert⟩,?_⟩
 intro S hS _ e ho hw
 refine gjI.ne2 (z:=z) ?_
 exact c.aCF hn data (hS.trans sub) pl he hg.toRoom.toStandard hH ha hu hd hBox hL aux ho hw
include data hBox hL aux in
theorem Context.nGG(ha:a≤316)(hu:u≤145)
  (rate:dPm s v z q g)(hbs:2*(a-1)≤ s)(hwv:2*(u-3)+1≤v):
  gWp H T j (20*s) v z 118023:=by
 obtain⟨B,hg,he,_⟩:=measure H.totalDegree (idx H) rate.1 (by omega)
 rw[Nat.mul_div_cancel_left _ (by decide:0<20)] at he
 refine⟨120,B,hg,?_⟩
 intro S hS _ e ho hw
 refine gjI.ne3 (z:=z) ?_
 exact c.jets.dPR he c.nHi c.valid hn
  (c.jets.dPb c.lift c.nHi c.char c.valid c.length c.top c.max)
  (by decide) (by decide) rate data.triple data.one data.two hH hd hBox hL aux
  ha hu hbs hwv (hS.trans sub) ho hw
theorem Context.back(ha:a≤335)
  (hs:33*v≤ s)(hbs:40*(a-1)≤ s)(hwv:2*(u-3)+1≤v):
  gWp H T j s v (118023^2) 118023:=by
 obtain⟨B,hg,he,_⟩:=measure H.totalDegree (idx H) hs (by omega)
 refine⟨120,B,hg,?_⟩
 intro S hS _ e ho hw
 have rate:=c.valid.aay
 push_cast
 refine gjI.ne4 ?_
 exact c.jets.dOH (l:=120) he c.valid hn (by change 120≤r.c;omega) (by decide) hH hd (by omega)
  (by omega) hwv (hS.trans sub) ho hw
include hBox hL in
theorem Context.solid(ha:a≤251)
  (hs:33*v≤ s)(hbs:40*(a-1)≤ s)(hwv:2*(u-3)+1≤v)
  (hx:∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧aeU k V ∧
   ∀z∈T₀,eval (j z) V=0):gWp H T j s v 7766500000 118023:=by
 obtain⟨B,hg,he,hv⟩:=measure H.totalDegree (idx H) hs (by omega)
 obtain⟨V,hV,hVd,hVk,hVz⟩:=hx
 refine⟨120,B,hg,?_⟩
 intro S hS _ e ho hw
 refine gjI.ne5 ?_
 exact c.jets.dPU he c.lift c.nHi c.char c.valid c.length c.top
  (by decide) (by decide) hv hH hd hBox hL ha (by omega) hwv
  ⟨V,hV,hVd,hVk,fun x h=>hVz x (sub (hS h))⟩ (hS.trans sub) ho hw
end
end aaa.bo9
end
end
section
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open Raw aeP
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:ahI k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{H G:ahI k}
 {S A:Finset (ahI k)}{y:K→ Coord→E}
def nHD(S:Finset (ahI k)):= ∑H∈S,H.totalDegree
def nHE(S:Finset (ahI k)):= ∑H∈S,Raw.index H
structure dFm(fam:Family) (y:K→ Coord→E) (F:ahI k) (S:Finset (ahI k)):Prop where
 atom:∀H∈S,Atom F H
 disjoint:∀H∈S, ∀G∈S,H≠G→IsRelPrime (toE H) (toE G)
 divides:(∏H∈S,H)∣F
 degree:nHD S≤F.totalDegree
 order:nHE S≤Raw.index F
 coverage:∀T⊆fam.aaR,(aPx y T F).card≤F.totalDegree + ∑H∈S,(aPx y T H).card
theorem nHu(hf:F≠0)(hi:Set.InjOn (fun z=>y z 0) (fam.aaR:Set K)):
  ∃S:Finset (ahI k),dFm fam y F S:=by
 induction F using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact False.elim (hf rfl)
 | h₂ F hu=>
  refine⟨∅,by simp,by simp,by simp,by simp[nHD],by simp[nHE],?_⟩
  intro T _
  simp[aPz hu]
 | h₃ F H hF hp ih=>
  obtain⟨S,hS⟩:=ih hF
  have he:=totalDegree_mul_of_isDomain hp.ne_zero hF
  have hu:=aGc hp.ne_zero hF
  have atom (G) (hg:G∈S):Atom (H*F) G:=
   ⟨(hS.atom G hg).prime,(hS.atom G hg).divides.trans (dvd_mul_left ..),(hS.atom G hg).positive⟩
  by_cases skip:Raw.index H=0∨H∣F
  · refine⟨S,atom,hS.disjoint,hS.divides.trans (dvd_mul_left ..),
     hS.degree.trans (by omega),hS.order.trans (by omega),?_⟩
    intro T ht
    have h₀:=hS.coverage T ht
    rw[aPy]
    rcases skip with hz|⟨Q,hq⟩
    · have hb:(aPx y T H).card≤H.totalDegree:=aPA hp hz (hi.mono ht)
      exact(card_union_le ..).trans (by omega)
    have hs:aPx y T H⊆aPx y T F:=by
     rw[hq,aPy]
     exact subset_union_left
    rw[union_eq_right.mpr hs]
    omega
  push Not at skip
  have ha:Atom (H*F) H:=⟨hp,dvd_mul_right ..,Nat.pos_of_ne_zero skip.1⟩
  have hn:H∉S:=fun hm=>skip.2 (hS.atom H hm).divides
  have hpair (G) (hg:G∈S):IsRelPrime (toE H) (toE G):=by
   apply(ha.aHq (E:=E)).prime.irreducible.isRelPrime_iff_not_dvd.mpr
   intro hd
   exact skip.2 (((aEQ hp ha.degree_pos).mp hd).trans (hS.atom G hg).divides)
  refine⟨insert H S,?_,?_,?_,?_,?_,?_⟩
  · intro G hg
    rcases mem_insert.mp hg with rfl|hg
    · exact ha
    exact atom G hg
  · intro G hg J hj hne
    rcases mem_insert.mp hg with rfl|hg'<;>rcases mem_insert.mp hj with rfl|hj'
    · exact False.elim (hne rfl)
    · exact hpair J hj'
    · exact(hpair G hg').symm
    exact hS.disjoint G hg' J hj' hne
  · rw[prod_insert hn]
    exact mul_dvd_mul (dvd_refl _) hS.divides
  · rw[nHD,sum_insert hn,he]
    exact Nat.add_le_add_left hS.degree _
  · rw[nHE,sum_insert hn,hu]
    exact Nat.add_le_add_left hS.order _
  intro T ht
  have h₀:=hS.coverage T ht
  rw[aPy,sum_insert hn]
  exact(card_union_le ..).trans (by omega)
end aaa.adI
end
end
section
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open Raw aeP
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:ahI k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{H G:ahI k}
 {S A:Finset (ahI k)}{y:K→ Coord→E}
open abk.asb
structure Launch19(ρ:K →+* k) (fam:Family) (F:ahI k) (E:Type) [Field E]
  [Algebra (Polynomial k) E]:Prop where
 ne:F≠0
 low:F.totalDegree≤334
 thin:Raw.index F≤145
 aOD:abo nyn 81 F
 head:altitude 132167 F<248*178276
 afN:∀z∈fam.aaR,eval (ajD E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F)=0
theorem nHt(ρ:K →+* k)(fam:Family)(fit:ajh fam 132167):
  ∃F:ahI k,Launch19 ρ fam F E:=by
 obtain⟨F,hF,hd,hw,hc,ha,_,hit⟩:=ndr (E:=E) (aSW ρ) (word ρ fam)
  IRSProfile.card_index (aTl ρ)
 refine⟨F,⟨hF,hd,hw,hc,ha,fun z hz=> ?_⟩⟩
 obtain⟨s,hs,hh⟩:=aTj ρ fam hz
 exact hit ((fam.g z).map ρ) s ((Polynomial.natDegree_map_le ..).trans (fit z hz)) hs.ge hh
theorem Launch19.box(h:Launch19 ρ fam F E)(hh:Atom F H):
  ayJ k (249*178286) (toE H):=
 aze (Raw.aFw.mp ((aFv 132167 h.ne hh.divides).trans (h.head.le.trans (by decide:248*178276≤249*178286))))
theorem Launch19.pack(h:Launch19 ρ fam F E)(g:bGa k fam (ajD E ρ fam)):
  ∃S:Finset (ahI k),dFm fam (ajD E ρ fam) F S:=
 nHu h.ne g.jets.values
theorem nHs(G:ahI k):
  Raw.index G-G.totalDegree≤weightedTotalDegree nyn G:=by
 apply Nat.sub_le_iff_le_add.mpr
 apply Finset.sup_le
 intro x hx
 have h₁:x.degree≤G.totalDegree:=le_sup (f:=Finsupp.degree) hx
 have h₂:Finsupp.weight nyn x≤weightedTotalDegree nyn G:=
  le_sup (f:=fun y=>Finsupp.weight nyn y) hx
 change ord x≤_
 rw[ad8]
 rw[adW] at h₁
 rw[nyo] at h₂
 omega
theorem nHv(h:(∏H∈S,H)≠0):
  (∑H∈S,(Raw.index H-H.totalDegree))≤weightedTotalDegree nyn (∏H∈S,H):=by
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert H S hn ih=>
  rw[prod_insert hn] at h
  have h₁:=left_ne_zero_of_mul h
  have h₂:=right_ne_zero_of_mul h
  rw[sum_insert hn,prod_insert hn,weightedTotalDegree_mul _ _ _ h₁ h₂]
  exact Nat.add_le_add (nHs _) (ih h₂)
theorem dFm.gap(a:dFm fam y F S)(h:Launch19 ρ fam F E):
  (∑H∈S,(Raw.index H-H.totalDegree))≤81:=by
 obtain⟨D,hd⟩:=a.divides
 have h₀:=h.ne
 have h₁:weightedTotalDegree nyn F≤81:=Finset.sup_le h.aOD
 rw[hd] at h₀ h₁
 rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at h₁
 exact(nHv (left_ne_zero_of_mul h₀)).trans (by omega)
end aaa.adI
end
end
section
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:ahI k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
variable{H G:ahI k}{env:bGa k fam (ajD E ρ fam)}
structure nHr(ρ:K →+* k) (fam:Family) (F:ahI k) (E:Type) [Field E]
  [Algebra (Polynomial k) E]:Prop extends Launch19 ρ fam F E where
 least:∀G:ahI k,Launch19 ρ fam G E→F.totalDegree≤G.totalDegree
theorem Launch19.minimize(h:Launch19 ρ fam F E):∃G:ahI k,nHr ρ fam G E:=by
 have h₀:∃n, ∃G:ahI k,Launch19 ρ fam G E∧G.totalDegree=n:=
  ⟨_,F,h,rfl⟩
 obtain⟨G,hg,hn⟩:=Nat.find_spec h₀
 refine⟨G,hg,fun P hp=> ?_⟩
 rw[hn]
 exact Nat.find_min' h₀ ⟨P,hp,rfl⟩
namespace nHr
variable(h:nHr ρ fam F E)
include h
theorem regular(a:Atom F H)(hi:3∈(toE H).vars):
  ∃z∈akt fam jets H,eval (jets z) (pderiv 3 (toE H))≠0:=by
 have hdeg:=(aFU h.ne a.divides).trans h.low
 have hd:=aoT ((ajn (E:=E) H).le.trans_lt
  (hdeg.trans_lt (by decide:334<2130706433))) hi
 have hd':=aBF 3 hd
 rw[pderiv_map] at hd hd'
 rw[ajn,ajn] at hd'
 have hd₀:pderiv 3 H≠0:=by
  intro hh
  exact hd (by rw[hh,map_zero])
 have hw:abo Fin.val (Raw.index H) (toE H):=
  agS.mp ((ajo (E:=E) H).le)
 have hu:Raw.index (pderiv 3 H)≤Raw.index H:=by
  rw[←ajo (E:=E),←pderiv_map]
  exact agS.mpr ((hw.pd 3).mono (Nat.sub_le ..))
 by_contra! hx
 obtain⟨J,hJ⟩:=a.divides
 have h₀:=h.ne
 rw[hJ] at h₀
 have hj:=right_ne_zero_of_mul h₀
 have hv (z) (hz:z∈fam.aaR):eval (jets z) (toE (pderiv 3 H*J))=0:=by
  have hh:=h.afN z hz
  rw[hJ,map_mul,map_mul,mul_eq_zero] at hh
  rw[map_mul,map_mul,mul_eq_zero,←pderiv_map]
  exact hh.imp_left (fun he=>hx z (mem_filter.mpr ⟨hz,he⟩))
 have hb:(pderiv 3 H*J).totalDegree<F.totalDegree:=by
  rw[totalDegree_mul_of_isDomain hd₀ hj,hJ,totalDegree_mul_of_isDomain a.prime.ne_zero hj]
  omega
 apply hb.not_ge
 refine h.least _ ⟨mul_ne_zero hd₀ hj,hb.le.trans h.low,le_trans ?_ h.thin,?_,
  lt_of_le_of_lt ?_ h.head,hv⟩
 · rw[aGc hd₀ hj,hJ,aGc a.prime.ne_zero hj]
   exact Nat.add_le_add_right hu _
 · have hx':weightedTotalDegree nyn F≤81:=Finset.sup_le h.aOD
   rw[hJ,weightedTotalDegree_mul _ _ _ a.prime.ne_zero hj] at hx'
   have he:abo nyn (weightedTotalDegree nyn H) H:=
    Finset.sup_le_iff.mp le_rfl
   have hj':abo nyn (weightedTotalDegree nyn J) J:=
    Finset.sup_le_iff.mp le_rfl
   exact((he.pd 3).mul hj').mono (by omega)
 rw[aFy hd₀ hj,hJ,aFy a.prime.ne_zero hj]
 exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans (aKW 3 hd₀ 132167)) _
theorem accessible(a:Atom F H)(hi:3∈(toE H).vars):
  Accessible (Ideal.span {toE H}):=by
 obtain⟨z,hz,hz'⟩:=h.regular a hi
 have hp:=(a.aHq (E:=E)).prime
 refine⟨Ideal.isPrime_span_singleton_of_prime hp,⟨_,hp.ne_zero,rfl⟩,E,
  inferInstance,inferInstance,jets z,?_⟩
 rw[Ideal.map_span,Set.image_singleton]
 have he:MvPolynomial.map (algebraMap E E) (toE H)=toE H:=by
  ext a
  rw[coeff_map]
  rfl
 rw[he]
 exact aAN hp (mem_filter.mp hz).2 hz'
end nHr
end aaa.adI
end
end
section
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:bon}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:aeH E J}
local notation "ν" => algebraMap (Polynomial k) E
open abk.agR bn6 adI.hI3 aae aeP adI.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open adI ProximityPrize.Benchmark abk.asb adI.nFt
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open aaq
variable{wide:Bool}
structure Ground(base:bGa k f j) (wide:Bool):Prop where
 frame:∃(ι₀:K →+* k) (P:Polynomial (Poly E)),
  Context base.basis ι₀ base.ι base.d j f.aaR primeK base.rate ∧
  2*base.rate.beta≤primeK∧Data k base.d j f.aaR P ∧
  wide=decide (4≤P.natDegree)
 bho:Nonempty (aCO f.aaR j 540 235 540 (f3C k f.aaR j 540) Entry.f3D)
theorem ground[CharP k primeK][Infinite k](fit:adI.ajh f 132167)
  (base:bGa k f (ajD E ρ f)):∃wide,Ground base wide:=by
 obtain⟨ι₀,c,hn⟩:=context base
 obtain⟨P,hP⟩:=abd ρ fit c.nHi
 exact⟨_,⟨ι₀,P,c,hn,hP,rfl⟩,⟨Entry.f3F ρ f (fun {_} h=>fit _ h)⟩⟩
structure Active(k:Type) [Field k] [Algebra (Polynomial k) E] (H:Poly E) (a u:ℕ):Prop
  extends TypeCap H a u where
 hi:3∈H.vars
 ha:a≤335
 hu:u≤145
 hp:ayJ k (249*178286) H
 nFz:Accessible (Ideal.span {H})
namespace Active
variable{base:bGa k f j}
variable(hH:Active k H a u)
include hH
theorem derivative:pderiv 3 H≠0:=
 aoT (hH.degree.le.trans_lt (hH.ha.trans_lt (by decide:335<primeK))) hH.hi
theorem low:3≤u:=hH.mem_index hH.hi
theorem bho(c:Ground base wide)
  (ho:dLX 540 235 a u 0 0 0≤187475410):
  dPO k f.aaR j 540 H:=
 c.bho.some.nyh (aB4.none ..) hH.toTypeCap hH.derivative
  isRelPrime_one_left Dp (dLY.checked hH.degree_pos (by have:=hH.low;omega) ho)
theorem short(c:Ground base wide)
  (hc:gwZ a u=true∨dLX 540 235 a u 0 0 0≤187475410):
  ∃V,V∉Ideal.span {H}∧V.totalDegree≤7652∧aeU k V ∧
   ∀z∈f.aaR,eval (j z) V=0:=by
 rcases hc with hc|hc
 · obtain⟨V,hV,hVd,_,hVk,hVz⟩:=base.supply'.aEn (aB4.none ..)
    hH.toTypeCap hH.derivative isRelPrime_one_left Dp
    (gwZ.sound hH.degree_pos (by have:=hH.low;omega) hc)
   exact⟨V,hV,hVd.trans Dp,hVk,hVz⟩
 obtain⟨V,hV,hVd,_,hVk,hVz⟩:=hH.bho c hc
 exact⟨V,hV,hVd.trans Dp,hVk,hVz⟩
theorem aeX(c:Ground base wide)(sub:T⊆f.aaR)
  (ht:dNg a u s v z L wide):gWp H T j s v z L:=by
 obtain⟨κ,P,fr,hn,data,hw⟩:=c.frame
 have hu:=hH.low
 rcases ht with ⟨rfl,hb,hs,hv,rfl|⟨ha,rfl,hc⟩⟩|⟨ho,hfx|hcx⟩
 · exact fr.back hn sub hH.toTypeCap hH.derivative hH.ha hs hb (by omega)
 · exact fr.solid hn sub hH.toTypeCap hH.derivative hH.hp Dp ha hs hb (by omega)
    (hH.short c hc)
 · rcases hfx with ⟨rfl,⟨hh,rfl,rfl,rfl⟩|⟨hh,rfl,rfl,rfl⟩⟩
   · have hq:4≤P.natDegree:=of_decide_eq_true (hw.symm.trans hh)
     exact fr.global hn data sub hH.toTypeCap hH.derivative hH.hp Dp (hH.bho c ho)
      hH.ha hH.hu (.higher hq) gkv
   have hq:P.natDegree≤3:=by
    have:=of_decide_eq_false (hw.symm.trans hh)
    omega
   exact fr.global hn data sub hH.toTypeCap hH.derivative hH.hp Dp (hH.bho c ho)
    hH.ha hH.hu (.cubic hq) gkw
 rcases hcx with ⟨rfl,ha,hs,hb,hv,hr⟩
 have hz:∃i,dPm (s/20) v z i (topδ19 z):=by
  rcases hr with h|h|h<;>exact⟨_,h⟩
 obtain⟨q,hq⟩:=hz
 rw[hs]
 exact fr.nGG hn data sub hH.toTypeCap hH.derivative hH.hp Dp (hH.bho c ho)
  ha hH.hu hq (by omega) (by omega)
end Active
end aaa.bo9
end
end
end
