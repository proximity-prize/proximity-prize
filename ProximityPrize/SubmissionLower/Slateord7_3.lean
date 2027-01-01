import ProximityPrize.SubmissionLower.SurfacePersist
import ProximityPrize.SubmissionLower.Arc014
set_option autoImplicit false
section
-- SweepPersist
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
namespace Trace
def pulse(v:ℕ):=if 181≤v then 77924 else if 175≤v then 78006 else if 165≤v then 78249 else if 97≤v then 80318 else if 55≤v then 84036 else 91673
def bound(v:ℕ):=if 181≤v then 13180 else if 175≤v then 12780 else if 165≤v then 11720 else if 97≤v then 6870 else if 55≤v then 3940 else 2100
theorem base_pulse(v:ℕ):77250≤pulse v∧pulse v≤91673:=by
 unfold pulse
 split_ifs<;>omega
theorem use_pulse{v:ℕ}{a b:ℚ}(hv:25≤v)(he:b≤(bound v:ℚ)*a):
  SpanFits v (pulse v) a b:=by
 unfold bound at he
 unfold pulse
 split
 · rename_i h
   rw[ite_eq_left h] at he
   exact Or.inl ⟨h,by decide,by simpa using he⟩
 rename_i ha₁
 rw[ite_eq_right ha₁] at he
 right
 split
 · rename_i h
   rw[ite_eq_left h] at he
   exact Or.inl ⟨h,by decide,by simpa using he⟩
 rename_i ha₀
 rw[ite_eq_right ha₀] at he
 right
 split
 · rename_i h
   rw[ite_eq_left h] at he
   exact Or.inl ⟨h,by decide,by simpa using he⟩
 rename_i h₀
 rw[ite_eq_right h₀] at he
 right
 split
 · rename_i h
   rw[ite_eq_left h] at he
   exact Or.inl ⟨h,by decide,by simpa using he⟩
 rename_i h
 rw[ite_eq_right h] at he
 split
 · rename_i h'
   rw[ite_eq_left h'] at he
   exact Or.inr (Or.inl ⟨h',by decide,by simpa using he⟩)
 rename_i h'
 rw[ite_eq_right h'] at he
 exact Or.inr (Or.inr ⟨hv,by decide,by simpa using he⟩)
theorem degree_budget{v:ℕ}:
  75318*456≤(pulse v-75318)*bound v:=by
 unfold pulse bound
 split_ifs<;>decide
/-- The residual plane after fixing the degree-nine factor has slope at most 164.
The determinant charge can use this smaller degree. -/
def slim(s v:ℕ):=if s≤172∧55≤v∧v<97 then 78606 else pulse v
theorem slim_base(s v:ℕ):77250≤ slim s v∧slim s v≤91673:=by
 unfold slim
 split
 · decide
 exact base_pulse _
theorem slim_span{s v:ℕ}{a b:ℚ}(hv:25≤v)(he:b≤(bound v:ℚ)*a):
  SpanFits v (slim s v) a b:=by
 unfold slim
 split
 · rename_i h
   have hu:bound v=3940:=by unfold bound;split_ifs<;>omega
   rw[hu] at he
   exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1,by decide,by simpa using he⟩))))
 exact use_pulse hv he
theorem slim_budget{s v:ℕ}(hs:s≤456):75318*s≤(slim s v-75318)*bound v:=by
 unfold slim
 split
 · have hu:bound v=3940:=by unfold bound;split_ifs<;>omega
   rw[hu];omega
 exact(Nat.mul_le_mul_left _ hs).trans degree_budget
end Trace
open Trace in
theorem Trace.long_fit[CharP E 2130706433]{c₀:ℕ}(h:Trace B₀ D T j₀ l s v₀ c₀)
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75318)
  (hs:v₀≤ s)(hv:25≤v₀)(hq:77250≤c₀∧c₀≤91673)
  (hs':75318*s≤(c₀-75318)*bound v₀)
  (hspan:∀a b:ℚ,b≤(bound v₀:ℚ)*a→ SpanFits v₀ c₀ a b)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.check d b ι u n r.x∉G):
  M.check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 generalize hδ:(18826:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:(c₀-75318)*t<2130706433:=by
  have ht₀:t≤37236:=by unfold t;omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show c₀-75318≤17000 by omega) ht₀) (by decide)
 have hw:r.wt b.d≤75318*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:Still (M.differential d) D ((c₀-75318)*t) H:=
  h.still hfee ht' (by
   have he:75318*t+(c₀-75318)*t=t*c₀:=by
    rw[←Nat.add_mul,Nat.add_sub_of_le (show 75318≤c₀ by omega),Nat.mul_comm]
   rw[←he]
   exact Nat.add_le_add_right hw _) (hjet.check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.thickened (hreg z hz).velocity _) hc.deriv
 have htotal:0<(c₀-75318)*t:=Nat.mul_pos (by omega) ht'
 refine⟨by simpa using hstill 0 htotal,?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.tangent_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
 by_cases hmid:affineDegree D≤(bound v₀:ℚ)*affineDegree G
 · exact h.tangent_wide hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) (hspan _ _ hmid) hs
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤(c₀-75318)*t*bound v₀:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  exact(total_of_cap hh).trans ((Nat.mul_le_mul_right s hw).trans (by
   have hbudget:=Nat.mul_le_mul_right t hs'
   rw[Nat.mul_right_comm 75318 s,Nat.mul_right_comm (c₀-75318) (bound v₀)] at hbudget
   exact hbudget))
 calc
  _≤(((c₀-75318)*t*bound v₀:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=(((c₀-75318)*t:ℕ):ℚ)*((bound v₀:ℚ)*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)
open Trace in
theorem Trace.wide_long[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ (pulse v₀))
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75318)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.check d b ι u n r.x∉G):
  M.check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D  :=
 h.long_fit hjet h₀ hreg h₁ h₂ hr hn hmax hs hv (base_pulse v₀)
  ((Nat.mul_le_mul_left _ hs').trans degree_budget) (fun _ _=>use_pulse hv)
  hl hp hd hgd hle ht hU hU' hU'' hdeg hR hR' hcheck
open Trace in
theorem Trace.slim_long[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ (slim s v₀))
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75318)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.check d b ι u n r.x∉G):
  M.check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D  :=
 h.long_fit hjet h₀ hreg h₁ h₂ hr hn hmax hs hv (slim_base s v₀)
  (slim_budget hs') (fun _ _=>slim_span hv)
  hl hp hd hgd hle ht hU hU' hU'' hdeg hR hR' hcheck
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
def Shadow.Isolated(d:Derivation ℤ E E)(G:Ideal (MvPolynomial Coord E))
  (R U V L:MvPolynomial Coord E):=
 ∀J:Ideal (MvPolynomial Coord E),J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
  Tangent ((scalarMotion d R).differential d) J→U∈J→V∈J→ L∉J→J≤G
theorem Trace.cap[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75318)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:96≤ s)(hv:96≤v₀)(hs':s≤420)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1610000)
  (ht:Tangent ((scalarMotion d R).differential d) G)
  (h₁:(scalarMotion d R).Small B₀.S s)(h₂:(scalarMotion d R).Small B₀.T v₀)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤210)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:Shadow.Isolated d G R U V L)
  (hcheck:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∉G):
  RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 (79366/(l:ℚ)):=by
 intro D hle hprime hdim
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 rw[←load_incident]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l s v₀ 79366:=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(mem_incident.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.sites y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hc,hc'⟩:=h.long hj rfl hreg' h₁ h₂ hr (by omega) hmax hs hv (by omega) hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheck
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.closed hj (hle hR) hrd hreg' h₂ hc' hc
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=prime_second hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end Aster71
end
end
section
-- SweepCurve
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem Trace.wide_closed(h:Trace B₀ D T j₀ l s v₀ (Trace.pulse v₀))
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hsp:(scalarMotion d R).Small B₀.T v₀)
  (htan:Tangent ((scalarMotion d R).differential d) D)
  (hsing:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hpay:=(Trace.base_pulse v₀).1
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[scalar_rate,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.sites z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.excess (load_unit h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤(Trace.pulse v₀) from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase hjet rfl hreg hs h.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 1 (4*L):=by
  refine g.orbit_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq (by decide) he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.excess
 refine cap_mono hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.chart E) (RingHom.ker φ) 1:=by
  apply Box.grow_coeff hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 have hpp:0<Trace.pulse v₀:=by omega
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hx:=mul_le_mul_of_nonneg_right (show(77250:ℚ)≤Trace.pulse v₀ by exact_mod_cast hpay)
  (show 0≤L*(w:ℚ) by positivity)
 linarith only[hx,show 0<L*(w:ℚ) by positivity]
end Aster71
end
end
section
-- SweepCap
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
theorem Trace.wide_cap[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75318)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)
  (ht:Tangent ((scalarMotion d R).differential d) G)
  (h₁:(scalarMotion d R).Small B₀.S s)(h₂:(scalarMotion d R).Small B₀.T v₀)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:Shadow.Isolated d G R U V L)
  (hcheck:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∉G):
  RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 ((Trace.pulse v₀)/(l:ℚ)):=by
 have hpos:0<Trace.pulse v₀:=lt_of_lt_of_le (by decide) (Trace.base_pulse v₀).1
 intro D hle hprime hdim
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 rw[←load_incident]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l s v₀ (Trace.pulse v₀):=
  ⟨hprime,hdim,he,hj.inj,fun z hz=>(mem_incident.mp hz).2,by simpa using hex⟩
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.sites y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hc,hc'⟩:=h.wide_long hj rfl hreg' h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheck
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.wide_closed hj (hle hR) hrd hreg' h₂ hc' hc
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=prime_second hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end Aster71
end
end
section
-- SweepShadow
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P J:Ideal (MvPolynomial Coord E)}
  {R F G Q:MvPolynomial Coord E} {B:Box Coord}
  {d:Derivation ℤ E E} {s v b w l:ℕ}
def tariffLimit (cut:Bool):=if cut then 40 else 1510
theorem split_wide [Infinite E] [CharP E 2130706433]
    (hp:P.IsPrime) (hd:dim P=2) (hm:R∈P) (hr:pderiv 3 R∉P)
    (ht:Tangent ((scalarMotion d R).differential d) P)
    (he:Speeds B l s v) (hs:25≤ s) (hmax:s≤456) (hv:25≤v)
    (hq:Prime Q) (ha:3∈Q.vars) (hl:Law Q 3 b w)
    (hb:2*(b-1)≤ s) (hb':b≤229) (hw:w≤98) (hws:33*v≤20*s+19) (hwv:2*(w-3)+1≤v)
    (hF:F∉Ideal.span {Q}) (hF':F.totalDegree≤7652) (hfw:WeightCap Fin.val 3284 F)
    {cut:Bool} (hcut:cut→175≤v∧400≤ s∧F.totalDegree≤253∧WeightCap Fin.val 110 F)
    (hqp:Q∈P) (hfp:F∈P) :
    ∃ L∉P,Tariff B s v L (tariffLimit cut) ∧
      (∃ g∈P,active g 2 ∧ ∀ x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
      ∀ J:Ideal (MvPolynomial Coord E),
      J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
      Tangent ((scalarMotion d R).differential d) J →
      Q∈J→F∈J→ L∉J→J≤P:=by
  have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
  have hn:=exact_elim hq hu hF
  have pd:=Projection.base_dim hp hd hm hr
  have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
  obtain ⟨L,hL,hL',hsep⟩:=remove pp pd hn
  have hq':WeightCap Fin.val w Q:=hl.index
  have h₁:=order_cap hq'
  have h₂:=order_cap hfw
  change (roll E 3 Q).natDegree*3≤w at h₁
  change (roll E 3 F).natDegree*3≤3284 at h₂
  have hfull:Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) (tariffLimit cut):=by
    unfold tariffLimit
    split
    · rename_i hz
      obtain ⟨hv₁,hs₁,hF₁,hF₂⟩:=hcut hz
      have hf₃:=order_cap hF₂
      change (roll E 3 F).natDegree*3≤110 at hf₃
      refine ⟨?_,?_⟩
      · rw [he.first]
        apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF₁) hn (dvd_refl _)
        have:=Nat.mul_le_mul_right b (show (roll E 3 F).natDegree≤36 by omega)
        omega
      rw [he.second]
      apply charge hq' hF₂ hn (dvd_refl _)
      have:=Nat.mul_le_mul_right w (show (roll E 3 F).natDegree≤36 by omega)
      omega
    refine ⟨?_,?_⟩
    · rw [he.first]
      apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
      have:=Nat.mul_le_mul_right b (show (roll E 3 F).natDegree≤1094 by omega)
      by_cases hs₀:s<45
      · have:(roll E 3 Q).natDegree≤5:=by omega
        omega
      omega
    · rw [he.second]
      apply charge hq' hfw hn (dvd_refl _)
      have:=Nat.mul_le_mul_right w (show (roll E 3 F).natDegree≤1094 by omega)
      omega
  have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=eliminate hqp hu hfp
  obtain ⟨a,heq⟩:=hL
  rw [heq] at hm' hn
  rw [heq,map_mul] at hfull
  have ha':Projection.lower E a∈P:=(pp.mem_or_mem hm').resolve_left hL'
  have hne:Projection.lower E a≠0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
      (right_ne_zero_of_mul hn)
  have hne':Projection.lower E L≠0:=fun h => hL' (show Projection.lower E L∈P by
    rw [h];exact Ideal.zero_mem _)
  have H:=hfull.first
  have K:=hfull.second
  rw [he.first] at H
  rw [he.second] at K
  have hd':=total_of_cap H
  have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤(tariffLimit cut)*v :=
    Finset.sup_le_iff.mpr K
  rw [totalDegree_mul_of_isDomain hne' hne] at hd'
  rw [weightedTotalDegree_mul _ _ _ hne' hne] at hw'
  obtain ⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
    (by have hm:tariffLimit cut≤1510:=by unfold tariffLimit;split <;> omega
        have:=Nat.mul_le_mul hm hmax
        omega)
  refine ⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
  · rw [he.first]
    exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
  · rw [he.second]
    exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
  · intro x hx
    rw [map_mul] at hx
    exact right_ne_zero_of_mul hx
  intro J hj hjd hjr hjr' hjt hjq hjf hjl
  have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
  have heq':=hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
    (fun h => hjl (Ideal.mul_mem_right _ _ h))
  exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
end
section
-- SweepPrices
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Trace
def buffer(v:ℕ):=pulse v*75318+1510*104000
def price(v:ℕ):=buffer v+117717
def cash(v:ℕ)(cut:Bool):=pulse v*75318+Shadow.tariffLimit cut*102948
def fresh(v:ℕ)(cut:Bool):=cash v cut+117717
theorem fresh_le(v:ℕ)(cut:Bool):fresh v cut≤price v:=by
 unfold fresh price cash buffer Shadow.tariffLimit
 split<;>omega
theorem wide_costs(v:ℕ)(cut:Bool){r:Rate}{l:ℕ}(hc:r.c+1≤117717)(hm:r.surface≤75318)
  (hprod:(r.c+1)*r.surface+117717≤7724500000):
  ((r.c+1:ℚ)/l)*(49000/l)≤(cash v cut)/(l:ℚ)^2 ∧
  ((pulse v)/(l:ℚ))*(r.surface/l)+((r.c+1:ℚ)/l)*((Shadow.tariffLimit cut:ℚ)/l)≤(cash v cut)/(l:ℚ)^2 ∧
  (cash v cut)/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤(fresh v cut)/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117717:=by exact_mod_cast hc
 have hv:(r.surface:ℚ)≤75318:=by exact_mod_cast hm
 unfold fresh cash Shadow.tariffLimit pulse
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · split_ifs<;>push_cast<;>linarith only[hh]
 · by_cases hx:r.c+1≤102948
   · split_ifs<;>push_cast<;>linarith only[hv,show(r.c:ℚ)+1≤102948 by exact_mod_cast hx]
   have hu:102948*r.surface≤(r.c+1)*r.surface:=
    Nat.mul_le_mul_right _ (by omega)
   have hm':(r.surface:ℚ)≤75031:=by
    exact_mod_cast (show r.surface≤75031 by omega)
   split_ifs<;>push_cast<;>linarith only[hh,hm']
 · push_cast;linarith only[hh]
end Aster71.Trace
end
end
section
-- SweepScalar
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{B:Box Coord}{s v l r:ℕ}{c:ℚ}{J:Type}
 {T:Finset J}{u:J→ Coord→E}
theorem Heavy.wide_scalar_tangent[CharP E p][Infinite E]
  (h:Heavy B P T u s v l c r)(hs:Speeds B l s v)(hc:Controlled B D T u s v)
  (hp:17000<p)(hr:49000≤r)
  (hH:H∈P)(hH':pderiv 3 H∉P)(hb:H.totalDegree≤229)
  (hD:D H∈Ideal.span {H})
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (u z) F=0):
  Tangent D P:=by
 have ht:=(Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
  (Ideal.mem_span_singleton_self H) 17000
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=regular_factor h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤106
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤106:=by exact_mod_cast hf'.trans he
   exact h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.impose hs hc hfv (n:=17000) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤229:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7652:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
end Aster71
end
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{M:Motion E Coord}{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
theorem Heavy.wide_implies_tangent[CharP E p][Infinite E]
  (h:Heavy B P T j s v l c m)(hs:Speeds B l s v)(hp:17000<p)
  (hr:49000≤ m)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hx:∀z∈T,Aligned d (j z) 3)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤229)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤229)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent ((scalarMotion d Q).differential d) P:=by
 have hv (z:K) (hz:z∈T):eval (j z) Q=0:=by
  rw[←aeval_eq_eval];exact h.sites z hz Q hH
 refine h.wide_scalar_tangent hs (hQ.controlled hs hb hw hx hv ha) hp hr hH hH'
  (hQ.ordinary.trans bmax) (by rw[scalar_fixed];exact Ideal.zero_mem _) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
  fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz R hR⟩
end Aster71
end
end
section
-- SweepBand
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem Trace.wide_trim[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75318)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)
  (hh:Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 49000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hb':b₀≤229)(hw:w₀≤98)(hws:33*v₀≤20*s+19)(hwv:2*(w₀-3)+1≤v₀)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:WeightCap Fin.val 3284 V)
  {cut:Bool}(hcut:cut→175≤v₀∧400≤ s∧V.totalDegree≤253∧WeightCap Fin.val 110 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤v₀)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 (((Trace.cash v₀ cut)/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117717:=by have:=hr.tight;omega
 have h₁:(scalarMotion d R).Small B₀.S s:=by
  rw[he.first];exact hLaw.first he.ordinary hb
 have h₂:(scalarMotion d R).Small B₀.T v₀:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) (by decide) (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.wide_implies_tangent he (p:=2130706433) (by decide) (by decide)
  hLaw hb hw' hjet.aligned hreg hR hR' hb' hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hcheck:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:Stable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R 49000:=
   ⟨hh,hjet,hR,hR',hreg',h₁,h₂,ht,h'⟩
  exact hstable.closed (by decide) hι hd' hchar hr hn hn' he.index hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (chart_two hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.split_wide hh.prime hh.dim_eq hR hR' ht he (hv.trans hs) hs' hv
  hU hi hu hb (by omega) hw hws hwv hV hVd hVw hcut hU' hmem
 have hgd:affineDegree G≤1982000:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:229*7652≤1982000)
 have hpd:=active_partial (hdeg.trans_lt (by decide:229<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 have hyc:=Trace.wide_cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (wide_costs v₀ cut (l:=l) hc hmax hr.charges.2.2.1.le).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hplus:0<Trace.pulse v₀:=lt_of_lt_of_le (by decide) (Trace.base_pulse v₀).1
 have hheavy:Heavy B₀ G Y₀ j₀ s v₀ l ((Trace.pulse v₀)/(l:ℚ)) r.surface:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheck (hheavy.singular hr (by omega) hj hreg₁ rfl h₁ h₂)
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{M N:Motion E Coord}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {s v l n y:ℕ}{a:ℚ}{P Q:Ideal (MvPolynomial Coord E)}
def Normal(d:Derivation ℤ E E)(M:Motion E Coord):=
 M.differential d M.D=M.D*M.R
theorem Orbit.flow_eq(h:Orbit φ M d δ)(g:Orbit φ N d δ)(hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0):
  unwind φ M.D (M.flow d) n=unwind φ N.D (N.flow d) n:=by
 ext i
 by_cases hi:i<n
 · have hm:=Horizontal.recurrence.mp (h.horizontal hc)
   have hn:=Horizontal.recurrence.mp (g.horizontal hc)
   induction i with
   | zero=>
    rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_eq_eval_zero]
    rw[unwind_value _ _ _ hi,unwind_value _ _ _ hi,Motion.flow,Motion.flow,hv]
   | succ i ih=>
    have hh:(i+1:F)≠0:=by
     simpa using (map_ne_zero_iff (φ.comp MvPolynomial.C) (RingHom.injective _)).mpr (hc i hi)
    apply mul_left_cancel₀ hh
    rw[←hm i (by omega),←hn i (by omega),ih (by omega)]
 simp only[unwind,Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi)]
open Polynomial in
theorem Orbit.check_iff(h:Orbit φ M d δ)(g:Orbit φ N d δ)(hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0)(b:f.Basis)(ι:K →+* E)(u:E)
  (hy:b.d≤y)(hn:2*y≤n):
  φ (M.check d b ι u n y)=0↔φ (N.check d b ι u n y)=0:=by
 have hh (L₁:Motion E Coord) (hz:Orbit φ L₁ d δ):
   Presents φ L₁.D (b.sourceL ι u L₁.D (L₁.flow d) n) (b.sourceR ι u L₁.D (L₁.flow d) n)
    ((translate ι u b.P).map (baseMap φ) -
     (translate ι u b.Q).map (baseMap φ)*unwind φ L₁.D (L₁.flow d) n)
    ((translate ι u b.R).map (baseMap φ) -
     (translate ι u b.S).map (baseMap φ)*unwind φ L₁.D (L₁.flow d) n) n:=
  ⟨hz.denom,defect_eval (fun _=>rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _,
   defect_eval (fun _=>rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _⟩
 have he:y+b.d+(y-b.d)≤n:=by omega
 unfold Motion.check
 rw[(hh M h).square_zero he,(hh N g).square_zero he,h.flow_eq g hv hc]
def Parallel(d:Derivation ℤ E E)(P:Ideal (MvPolynomial Coord E))(M N:Motion E Coord):=
 ∀A,N.D*M.differential d A-M.D*N.differential d A∈P
theorem Parallel.tangent(h:Parallel d P M N)(hp:Q.IsPrime)(hle:P≤Q)
  (hm:M.D∉Q)(ht:Tangent (M.differential d) Q):Tangent (N.differential d) Q:=by
 intro A hA
 have hh:M.D*N.differential d A∈Q:=by
  have:=Q.sub_mem (Q.mul_mem_left N.D (ht A hA)) (hle (h A))
  simpa only[sub_sub_cancel] using this
 exact(hp.mem_or_mem hh).resolve_left hm
theorem Parallel.check(h:Parallel d P M N)(hp:Q.IsPrime)(hle:P≤Q)
  (hm:M.D∉Q)(hn:N.D∉Q)(ht:Tangent (M.differential d) Q)
  (hM:Normal d M)(hN:Normal d N)(hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0)(b:f.Basis)(ι:K →+* E)(u:E)
  (hy:b.d≤y)(hlen:2*y≤n):
  M.check d b ι u n y∈Q↔N.check d b ι u n y∈Q:=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point Q hp
 have hm':φ M.D≠0:=hm
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh ht hm' (by rw[show M.differential d M.D=M.D*M.R from hM,map_mul])
 have he (A:MvPolynomial Coord E):φ (N.differential d A)=φ N.D*δ (φ A):=by
  have h₀:=RingHom.mem_ker.mp (hle (h A))
  rw[map_sub,map_mul,map_mul,hδ.coeff,sub_eq_zero,mul_left_comm] at h₀
  exact mul_left_cancel₀ hm' h₀.symm
 have hn':φ N.D≠0:=hn
 have hg:Orbit φ N d δ:=by
  refine⟨he,hn',mul_left_cancel₀ hn' ?_⟩
  rw[←he,show N.differential d N.D=N.D*N.R from hN,map_mul]
 exact hδ.check_iff hg hv hc b ι u hy hlen
theorem Heavy.parallel(h:Heavy B P T j s v l a 49000)(hs:Speeds B l s v)
  (hu:s≤456)(hM:M.Small B.S s)(hN:N.Small B.S 456)
  (hm:∀z∈T,M.Regular d (j z))(hn:∀z∈T,N.Regular d (j z)):
  Parallel d P M N:=by
 rw[hs.first] at hM hN
 have hh (i:Coord):N.D*M.v i-M.D*N.v i∈P:=by
  refine h.contains (hs.ordinary_charge _) (t:=1) (by decide) ?_ ?_
  · have h₀:=total_of_cap (hN.denom.mul (hM.velocity i))
    have h₁:=total_of_cap (hM.denom.mul (hN.velocity i))
    have h₂:=(totalDegree_sub ..).trans (max_le_max h₀ h₁)
    omega
  intro z hz
  rw[thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
   mul_left_comm,sub_self]
 intro A
 unfold Motion.differential
 rw[dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
  add_sub_add_left_eq_sub,←sum_sub_distrib]
 apply Ideal.sum_mem
 intro i _
 rw[←mul_assoc,←mul_assoc,←sub_mul]
 exact Ideal.mul_mem_right _ _ (hh i)
end Aster71
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{B:Box Coord}{s v l r:ℕ}{c:ℚ}{J:Type}
 {T:Finset J}{u:J→ Coord→E}
theorem Heavy.fast_tangent[CharP E p][Infinite E]
  (h:Heavy B P T u s v l c r)(hs:Speeds B l s v)(hc:Controlled B D T u s v)
  (hp:18700<p)(hr:49000≤r)
  (hH:H∈P)(hH':pderiv 3 H∉P)(hb:H.totalDegree≤259)
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (u z) F=0):
  Tangent D P:=by
 have ht:=h.impose hs hc (F:=H) (n:=18700)
  (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz H hH) (by omega)
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=regular_factor h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤106
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤106:=by exact_mod_cast hf'.trans he
   exact h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.impose hs hc hfv (n:=18700) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤259:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7652:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
end Aster71
end
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{M:Motion E Coord}{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
theorem Heavy.fast_implies_tangent[CharP E p][Infinite E]
  (h:Heavy B P T j s v l c m)(hs:Speeds B l s v)(hp:18700<p)
  (hr:49000≤ m)
  {M:Motion E Coord}(hQ:Law Q 3 b w)
  (h₁:M.Small B.S s)(h₂:M.Small B.T v)(hx:∀z∈T,M.Regular d (j z))
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤259)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤259)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent (M.differential d) P:=by
 refine h.fast_tangent hs (Motion.controlled h₁ h₂ hx) hp hr hH hH'
  (hQ.ordinary.trans bmax) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
  fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz R hR⟩
end Aster71
end
end
section
-- SweepShort
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
theorem PolyBox.wide_short(h:PolyBox k w₀ R)
  (hw:w₀≤1100000000)(ht:R.totalDegree≤229):ShortEq k R:=by
 obtain⟨F,rfl,hF⟩:=h.descent
 have hf:F.support=(MvPolynomial.map ν F).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤229:=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine⟨F,932,1133000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':WeightCap Fin.val (229*3) (MvPolynomial.map ν F):=
    (weight_ordinary (k:=3) (fun j:Coord=>by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega
theorem Derived.wide_short(h:Derived d R S)(hd:NaturalDeriv k d)
  (hR:PolyBox k w₀ R)(hw:w₀≤1100000000)(ht:R.totalDegree≤229):
  ShortEq k S:=(h.polyBox hd hR).wide_short hw (h.total ht)
end Aster71
end
end
section
-- SweepReduced
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem JetData.wide_reduced[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75318)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤229)(hw':w₀≤98)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  {cut:Bool}(haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   (cut→175≤v₀∧400≤ s∧V.totalDegree≤253∧WeightCap Fin.val 110 V) ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 ((Trace.fresh v₀ cut)/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hcut,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117717:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.wide_costs v₀ cut (l:=l) hc hmax hr.charges.2.2.1.le
 intro P hP hprime hdim
 let W₀:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(49000/l)
 let M₀:=coeff (B₀.chart E) P 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=incident_sub
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:=((hj.curve hu hi (by omega:b₀<2130706433) he hb hw hr
  (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:(Trace.cash v₀ cut)/(l:ℚ)^2≤(Trace.fresh v₀ cut)/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ s v₀ l C₀ 49000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤v₀:=by omega
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hh₁:Heavy B₀ P S₀ j₀ s v₀ l C₀ 49000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.wide_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
  hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw hcut (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.wide_short hd' hU hu' (hu.ordinary.trans hb'))
  (hU.wide_short hu' (hu.ordinary.trans hb')) hVk
end Aster71
end
end
