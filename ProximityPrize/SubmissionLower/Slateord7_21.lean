import ProximityPrize.SubmissionLower.Slateord7_7
import ProximityPrize.SubmissionLower.SurfaceCurve
set_option linter.all false

set_option Elab.async false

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
def pulse(v:ℕ):=if 181≤v then 77886 else if 175≤v then 77968 else if 165≤v then 78211 else if 97≤v then 80278 else if 55≤v then 83994 else 91628
def bound(v:ℕ):=if 181≤v then 13180 else if 175≤v then 12780 else if 165≤v then 11720 else if 97≤v then 6870 else if 55≤v then 3940 else 2100
theorem base_pulse(v:ℕ):77250≤pulse v∧pulse v≤91628:=by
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
  75281*456≤(pulse v-75281)*bound v:=by
 unfold pulse bound
 split_ifs<;>decide
/-- The residual plane after fixing the degree-nine factor has slope at most 164.
The determinant charge can use this smaller degree. -/
def slim(s v:ℕ):=if s≤172∧55≤v∧v<97 then 78568 else pulse v
theorem slim_base(s v:ℕ):77250≤ slim s v∧slim s v≤91628:=by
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
theorem slim_budget{s v:ℕ}(hs:s≤456):75281*s≤(slim s v-75281)*bound v:=by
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
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75281)
  (hs:v₀≤ s)(hv:25≤v₀)(hq:77250≤c₀∧c₀≤91628)
  (hs':75281*s≤(c₀-75281)*bound v₀)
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
 generalize hδ:(18817:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:(c₀-75281)*t<2130706433:=by
  have ht₀:t≤37236:=by unfold t;omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show c₀-75281≤17000 by omega) ht₀) (by decide)
 have hw:r.wt b.d≤75281*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:Still (M.differential d) D ((c₀-75281)*t) H:=
  h.still hfee ht' (by
   have he:75281*t+(c₀-75281)*t=t*c₀:=by
    rw[←Nat.add_mul,Nat.add_sub_of_le (show 75281≤c₀ by omega),Nat.mul_comm]
   rw[←he]
   exact Nat.add_le_add_right hw _) (hjet.check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.thickened (hreg z hz).velocity _) hc.deriv
 have htotal:0<(c₀-75281)*t:=Nat.mul_pos (by omega) ht'
 refine⟨by simpa using hstill 0 htotal,?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.tangent_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
 by_cases hmid:affineDegree D≤(bound v₀:ℚ)*affineDegree G
 · exact h.tangent_wide hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) (hspan _ _ hmid) hs
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤(c₀-75281)*t*bound v₀:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  exact(total_of_cap hh).trans ((Nat.mul_le_mul_right s hw).trans (by
   have hbudget:=Nat.mul_le_mul_right t hs'
   rw[Nat.mul_right_comm 75281 s,Nat.mul_right_comm (c₀-75281) (bound v₀)] at hbudget
   exact hbudget))
 calc
  _≤(((c₀-75281)*t*bound v₀:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=(((c₀-75281)*t:ℕ):ℚ)*((bound v₀:ℚ)*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)
open Trace in
theorem Trace.wide_long[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ (pulse v₀))
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75281)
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
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75281)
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
