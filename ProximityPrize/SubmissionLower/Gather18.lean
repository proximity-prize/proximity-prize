import ProximityPrize.SubmissionLower.QuinticTangent18
import ProximityPrize.SubmissionLower.SurfaceSection
import ProximityPrize.SubmissionLower.Slateord7_7
import ProximityPrize.SubmissionLower.SurfaceCurve
import ProximityPrize.SubmissionLower.Slateord7_21
import ProximityPrize.SubmissionLower.Slateord7_20
import ProximityPrize.SubmissionLower.Slateord7_23
import ProximityPrize.SubmissionLower.Slateord7_3
import ProximityPrize.SubmissionLower.GraphPass18
import ProximityPrize.SubmissionLower.MixStart18
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
section SurfaceGuardProof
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
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure Stable18(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:MidRate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E)(limit:ℕ:=50000):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) limit
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₁:(scalarMotion d Q).Small B.S s
 speed₂:(scalarMotion d Q).Small B.T v
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).mid_check d basis ι u n r.x∈P
theorem Stable18.reconstruct{limit:ℕ}(h:Stable18 P T basis ι u d j n r B l s v Q limit)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤49584)(hn₀:49000≤limit):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[Aster71.scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₀:1≤((r.c+1:ℚ)/l)*((limit:ℚ)/l):=by
  rw[div_mul_div_comm,le_div_iff₀ (by positivity),one_mul]
  have hc:=hr.bounds.2.2.2.1
  exact_mod_cast (Nat.mul_le_mul ht ht).trans ((by decide:49584*49584≤95000*49000).trans
   (Nat.mul_le_mul (by omega) hn₀))
 have hm:=h.heavy.moving h₀ h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end Aster71
end
end SurfaceGuardProof
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
theorem nA9W(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49000≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49000:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(270000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*49000*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=270000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem Stable18.closed{limit:ℕ}(h:Stable18 D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R limit)
  (ht:49000≤limit)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) hl ht
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*v₀*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply nA9W _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end Aster71
end
end
section
-- SweepPersist
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
namespace Trace
def nav8(v:ℕ):=if 181≤v then 78027 else if 175≤v then 78108 else if 165≤v then 78352 else if 97≤v then 80423 else if 55≤v then 84146 else 91794
def bound18(v:ℕ):=if 181≤v then 13180 else if 175≤v then 12780 else if 165≤v then 11720 else if 97≤v then 6870 else if 55≤v then 3940 else 2100
theorem na7h(v:ℕ):77250≤nav8 v∧nav8 v≤91794:=by
 unfold nav8
 split_ifs<;>omega
theorem nC5i{v:ℕ}{a b:ℚ}(hv:25≤v)(he:b≤(bound18 v:ℚ)*a):
  SpanFits v (nav8 v) a b:=by
 unfold bound18 at he
 unfold nav8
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
theorem nmH9{v:ℕ}:
  75417*456≤(nav8 v-75417)*bound18 v:=by
 unfold nav8 bound18
 split_ifs<;>decide
end Trace
open Trace in
theorem Trace.np9j[CharP E 2130706433]{c₀:ℕ}(h:Trace B₀ D T j₀ l s v₀ c₀)
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75417)
  (hs:v₀≤ s)(hv:25≤v₀)(hq:77250≤c₀∧c₀≤91794)
  (hs':75417*s≤(c₀-75417)*bound18 v₀)
  (hspan:∀a b:ℚ,b≤(bound18 v₀:ℚ)*a→ SpanFits v₀ c₀ a b)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.mid_check d b ι u n r.x∉G):
  M.mid_check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.mid_check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 generalize hδ:(18850:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:(c₀-75417)*t<2130706433:=by
  have ht₀:t≤37223:=by unfold t;omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show c₀-75417≤17000 by omega) ht₀) (by decide)
 have hw:r.wt b.d≤75417*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:Still (M.differential d) D ((c₀-75417)*t) H:=
  h.still hfee ht' (by
   have he:75417*t+(c₀-75417)*t=t*c₀:=by
    rw[←Nat.add_mul,Nat.add_sub_of_le (show 75417≤c₀ by omega),Nat.mul_comm]
   rw[←he]
   exact Nat.add_le_add_right hw _) (hjet.mid_check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.thickened (hreg z hz).velocity _) hc.deriv
 have htotal:0<(c₀-75417)*t:=Nat.mul_pos (by omega) ht'
 refine⟨by simpa using hstill 0 htotal,?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.tangent_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
 by_cases hmid:affineDegree D≤(bound18 v₀:ℚ)*affineDegree G
 · exact h.tangent_wide hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) (hspan _ _ hmid) hs
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤(c₀-75417)*t*bound18 v₀:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  exact(total_of_cap hh).trans ((Nat.mul_le_mul_right s hw).trans (by
   have hbudget:=Nat.mul_le_mul_right t hs'
   rw[Nat.mul_right_comm 75417 s,Nat.mul_right_comm (c₀-75417) (bound18 v₀)] at hbudget
   exact hbudget))
 calc
  _≤(((c₀-75417)*t*bound18 v₀:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=(((c₀-75417)*t:ℕ):ℚ)*((bound18 v₀:ℚ)*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)
open Trace in
theorem Trace.nDx3[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ (nav8 v₀))
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75417)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1982000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤247)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.mid_check d b ι u n r.x∉G):
  M.mid_check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D  :=
 h.np9j hjet h₀ hreg h₁ h₂ hr hn hmax hs hv (na7h v₀)
  ((Nat.mul_le_mul_left _ hs').trans nmH9) (fun _ _=>nC5i hv)
  hl hp hd hgd hle ht hU hU' hU'' hdeg hR hR' hcheck
end Aster71
end
end
section
-- SweepCurve
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem Trace.nDx1(h:Trace B₀ D T j₀ l s v₀ (Trace.nav8 v₀))
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hsp:(scalarMotion d R).Small B₀.T v₀)
  (htan:Tangent ((scalarMotion d R).differential d) D)
  (hsing:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hpay:=(Trace.na7h v₀).1
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[Aster71.scalar_rate,map_mul])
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
  exact_mod_cast (show T.card*l≤(Trace.nav8 v₀) from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x:=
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
  refine g.coupled_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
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
 have hpp:0<Trace.nav8 v₀:=by omega
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 have hx:=mul_le_mul_of_nonneg_right (show(77250:ℚ)≤Trace.nav8 v₀ by exact_mod_cast hpay)
  (show 0≤L*(w:ℚ) by positivity)
 linarith only[hx,show 0<L*(w:ℚ) by positivity]
end Aster71
end
end
section
-- SweepCap
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
theorem Trace.nDx0[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75417)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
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
  (hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G):
  RateCap (B₀.chart E) G T j₀ (fun _=>1) 1 ((Trace.nav8 v₀)/(l:ℚ)):=by
 have hpos:0<Trace.nav8 v₀:=lt_of_lt_of_le (by decide) (Trace.na7h v₀).1
 intro D hle hprime hdim
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 rw[←load_incident]
 by_contra hex
 have h:Trace B₀ D U₁ j₀ l s v₀ (Trace.nav8 v₀):=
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
 obtain⟨hc,hc'⟩:=h.nDx3 hj rfl hreg' h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheck
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.nDx1 hj (hle hR) hrd hreg' h₂ hc' hc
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
-- SweepPrices
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Trace
def cash18(v:ℕ)(cut:Bool):=nav8 v*75417+Shadow.tariffLimit cut*103092
def na27(v:ℕ)(cut:Bool):=cash18 v cut+117879
theorem nf40(v:ℕ)(cut:Bool){r:MidRate}{l:ℕ}(hc:r.c+1≤117879)(hm:r.surface≤75417)
  (hprod:(r.c+1)*r.surface+117879≤7745500000):
  ((r.c+1:ℚ)/l)*(49000/l)≤(cash18 v cut)/(l:ℚ)^2 ∧
  ((nav8 v)/(l:ℚ))*(r.surface/l)+((r.c+1:ℚ)/l)*((Shadow.tariffLimit cut:ℚ)/l)≤(cash18 v cut)/(l:ℚ)^2 ∧
  (cash18 v cut)/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤(na27 v cut)/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117879:=by exact_mod_cast hc
 have hv:(r.surface:ℚ)≤75417:=by exact_mod_cast hm
 unfold na27 cash18 Shadow.tariffLimit nav8
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 · split_ifs<;>push_cast<;>linarith only[hh]
 · by_cases hx:r.c+1≤103092
   · split_ifs<;>push_cast<;>linarith only[hv,show(r.c:ℚ)+1≤103092 by exact_mod_cast hx]
   have hu:103092*r.surface≤(r.c+1)*r.surface:=
    Nat.mul_le_mul_right _ (by omega)
   have hm':(r.surface:ℚ)≤75130:=by
    exact_mod_cast (show r.surface≤75130 by omega)
   split_ifs<;>push_cast<;>linarith only[hh,hm']
 · push_cast;linarith only[hh]
end Aster71.Trace
end
end
section
-- SweepBand
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem Trace.nDx6[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75417)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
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
  Cap (load G T j₀ (fun _=>1)) 2 (((Trace.cash18 v₀ cut)/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117879:=by have:=hr.tight;omega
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
 have hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:Stable18 G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R 49000:=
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
 have hyc:=Trace.nDx0 hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (nf40 v₀ cut (l:=l) hc hmax hr.charges.2.2.1.le).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 have hplus:0<Trace.nav8 v₀:=lt_of_lt_of_le (by decide) (Trace.na7h v₀).1
 have hheavy:Heavy B₀ G Y₀ j₀ s v₀ l ((Trace.nav8 v₀)/(l:ℚ)) r.surface:=
  ⟨hh.prime,hh.dim_eq,fun z hz=>hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
   by positivity,hyc,hex⟩
 exact hcheck (hheavy.mid_singular hr (by omega) hj hreg₁ rfl h₁ h₂)
end Aster71
end
end
section
-- SweepReduced
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem JetData.nDx5[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75417)(hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:v₀≤ s)(hv:25≤v₀)(hs':s≤456)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤229)(hw':w₀≤98)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  {cut:Bool}(haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   (cut→175≤v₀∧400≤ s∧V.totalDegree≤253∧WeightCap Fin.val 110 V) ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 ((Trace.na27 v₀ cut)/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hcut,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117879:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.nf40 v₀ cut (l:=l) hc hmax hr.charges.2.2.1.le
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
 have hcur:=((hj.mid_curve hu hi (by omega:b₀<2130706433) he hb hw hr
  (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:(Trace.cash18 v₀ cut)/(l:ℚ)^2≤(Trace.na27 v₀ cut)/(l:ℚ)^2:=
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
 exact Trace.nDx6 (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
  hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw hcut (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.wide_short hd' hU hu' (hu.ordinary.trans hb'))
  (hU.wide_short hu' (hu.ordinary.trans hb')) hVk
end Aster71
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field E][Field k][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
 {H D:MvPolynomial Coord E}{B:Box Coord}
 {b u n s r t z l m κ ε p q:ℕ}{bs:List ShiftBand18}
 {fam:Family}{T S:Finset K}{y:K→ Coord→E}
def naY5(u:ℕ):=Trace.na27 (vRate u) false
theorem naY5.positive(u:ℕ):(0:ℚ)<naY5 u:=by
 exact_mod_cast (show 0<naY5 u by unfold naY5 Trace.na27;omega)
theorem nf41(g:MidConcrete k fam y)
  (hb:b≤229)(hu:15≤u)(hw:u≤98)
  (hc:Band B H b u (sRate b u) (vRate u) l)(hin:S⊆fam.labels)
  (hR:PolyBox k m H)(hm:m≤1100000000)
  (hx:aux k S y 7619 H){e:K→ℕ}(ho:∀a∈S,H∈thick (y a) (e a))
  (hw₀:0 < ∑a∈S,e a):
  B.Scene H S y e ((naY5 u:ℚ)/(l:ℚ)^2) (117879/(l:ℚ)):=by
 have hj:=g.jets_at hin
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hn:=g.properties.length
 have hx':=g.rates.bounds.2.2.1
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx
 refine hc.mid_scene g.rates (by decide) hj ho hw₀ (naY5.positive _).le ?_
 exact hj.nDx5 (cut:=false) hc.speed hι g.properties.deriv g.properties.char g.rates
  (by omega) g.properties.upper g.rates.ceiling hc.scale hc.multiple
  (hc.speed.vertical.trans hc.room.flat.le)
  (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
  hc.law hc.deg hc.indexSpeed (by unfold sRate;omega)
  hc.active hb hw hc.prime hR hm
  ⟨V,hV,hdeg.trans (by decide),hfw,by simp,hsf,hv⟩
namespace Full
variable(h:Full fam y H b u T)
include h
theorem nDx4(g:MidConcrete k fam y)
  (hb:b≤229)(hu:15≤u)(hw:u≤98)
  (hR:PolyBox k m H)(hm:m≤1100000000)(hx:aux k T y 7619 H):
  Nonempty (Priced18 H T y b u (originRate b u) (naY5 u)):=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 refine⟨⟨B,l,hg,nf41 g hb hu hw (hg.band h.toTypeCap h.active) h.inside hR hm hx ?_ ?_⟩⟩
 · intro a ha
   rw[thick_one,aeval_eq_eval]
   exact h.vanishes a ha
 simpa using card_pos.mpr h.nonempty
theorem nDx2(g:MidConcrete k fam y)
  (hp:Prior D fam.labels y 144500 63000 r t z)(hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)(hm:m≤1100000000)
  (hb:b≤229)(hu:15≤u)(hw:u≤98)
  (hc:(occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum)
  (hn:0<n)(hs:40*b≤ s+40)
  (he:receipt18 (vRate u) b u r t z n b b s (naY5 u) κ ε p q bs):
  T.card<n:=by
 have hx:=g.supply'.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) (by decide) hc
 by_contra! hcard
 obtain⟨S,hS,hSn⟩:=exists_subset_card_eq hcard
 have he':=he.origin h.low h.small hs
 refine SmallLicensed.deny he' g.supply hp h.toTypeCap h.active h.derivative ha
  (naY5.positive _) (hS.trans h.inside) hSn (card_pos.mp (hSn.symm ▸ hn))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb₁ e ho hw₁
 exact nf41 g hb hu hw hb₁ (hS.trans h.inside) hR hm (hx.subset (hS.trans h.inside)) ho hw₁
end Full
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J ι:Type} [Field E]
 {H D:MvPolynomial Coord E}{V:Submodule E (MvPolynomial Coord E)}
 {a w z r t j n:ℕ}{T:Finset J}{y:J→ Coord→E}
theorem Stage.prior18(h:Stage T y a w j V)
  (hp:Prior D T y a w r t z):
  finrank E V≤debit a w ((j-z)*r) ((j-z)*t):=by
 have hn:=pow_ne_zero (j-z) hp.ne
 have he:∀p∈V,D^(j-z)∣p:=
  fun p hh=>hp.divides (h.cap hh) (h.contact p hh)
 rw[←extract_eq hn he]
 refine Envelope.rank (Envelope.of_extraction h.cap hn ?_ ?_)
 · rw[pow_degree hp.ne]
   exact Nat.mul_le_mul_left _ hp.degree
 rw[idx_pow hp.ne]
 exact Nat.mul_le_mul_left _ hp.index
theorem Supply.prior18{P:ℕ→MvPolynomial Coord E→ Prop}{σ:ℚ}
  (s:Supply T y a w n P σ)(hp:Prior D T y a w r t z):
  σ≤((z*debit a w 0 0+occupancy a w r t 0 0 0 n:ℕ):ℚ):=by
 let f:=fun i:ℕ=>debit a w ((i+1-z)*r) ((i+1-z)*t)
 refine s.lower.trans (Nat.cast_le.mpr (le_trans
  (show(∑i∈range n,finrank E (s.spaces i))≤ ∑i∈range n,f i from
   sum_le_sum fun i hi=>(s.proper i (mem_range.mp hi)).prior18 hp) ?_))
 refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (show n≤z+n by omega))
  (f:=f) (fun i _ _=>Nat.zero_le _)) ?_
 rw[sum_range_add]
 apply add_le_add
 · have eq: ∑i∈range z,f i= ∑_i∈range z,debit a w 0 0:=by
    apply sum_congr rfl
    intro i hi
    have:=mem_range.mp hi
    simp only[f,show i+1-z=0 by omega,zero_mul]
   rw[eq,sum_const,card_range,smul_eq_mul]
 unfold occupancy
 apply sum_le_sum
 intro i _
 simp only[f,roomAt,show z+i+1-z=i+1 by omega,mul_zero,zero_add,le_refl]
theorem Prior.nb06{s:Finset ι}{F:ι→MvPolynomial Coord E}{b u:ι→ℕ}
  (hp:∀i∈s,Prior (F i) T y a w (b i) (u i) z)
  (hc:∀i∈s, ∀j∈s,i≠j→IsRelPrime (F i) (F j)):
  Prior (∏i∈s,F i) T y a w (∑i∈s,b i) (∑i∈s,u i) z:=by
 classical
 induction s using Finset.induction_on with
 | empty=>
  rw[prod_empty,sum_empty,sum_empty]
  exact none ..
 | @insert i s hi ih=>
  rw[prod_insert hi,sum_insert hi,sum_insert hi]
  have hs:s⊆insert i s:=subset_insert _ _
  apply(hp i (mem_insert_self ..)).two
   (ih (fun j hj=>hp j (hs hj)) (fun j hj k hk=>hc j (hs hj) k (hs hk)))
  exact IsRelPrime.prod_right fun j hj=>
   hc i (mem_insert_self ..) j (hs hj) (fun h=>hi (h.symm ▸ hj))
theorem nm9U:debit 144500 63000 0 0=803242424113670751:=by
 have hh:=debitI_eq 144500 63000 0 0
 have hh':amt (debitI 144500 63000 0 0)=864*803242424113670751:=by decide+kernel
 omega
def nat4(r t z:ℕ):Prop:=
 naL8<z*803242424113670751+na2g 144500 63000 r t 0 0 0
instance:Decidable (nat4 r t z):=by unfold nat4;infer_instance
theorem MidSetup.na0G{fam:Family}{y₀:K→ Coord→E} [Infinite E]
  (g:MidSetup fam y₀)(hp:Prior D fam.labels y₀ 144500 63000 r t z)
  (hr:0<r)(ht:0<t):nat4 r t z:=by
 have hs:=g.supply.prior18 hp
 rw[nm9U] at hs
 rw[nat4,na3j hr ht]
 exact Nat.cast_lt.mp (nc6L.trans_le hs)
theorem MidSetup.na6R{fam:Family}{y₀:K→ Coord→E} [Infinite E]
  (g:MidSetup fam y₀)(hp:Prior D fam.labels y₀ 144500 63000 r t 400)
  (hr:t≤3*r):t≤32:=by
 by_contra! h
 have hx:nat4 11 33 400:=g.na0G
  (hp.narrow le_rfl le_rfl (by omega) (by omega) le_rfl) (by decide) (by decide)
 exact(by decide+kernel:¬ nat4 11 33 400) hx
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
structure Packet18(E:Type) [Field E] [Algebra (Polynomial k) E]
  (ρ:K →+* k)(fam:Family)(F:Form k)
  (g:MidConcrete k fam (fieldJet E ρ fam)):Prop where
 count:fam.labels.card=264940000000000000
 chord:∃B V G a w,Chord fam.r fam.g fam.labels B V G a w ∧
  a+953≤B.natDegree∧B.natDegree+a≤1074
 fits:Fits fam 132145
 seed:Launch18 ρ fam F E
 quota:(F.totalDegree≤97∧Raw.index F≤47)∨(MoreData (ρ:=ρ) g ∧
  ((F.totalDegree≤233∧Raw.index F≤103)∨MotionData (ρ:=ρ) g))
namespace Packet18
variable{g:MidConcrete k fam (fieldJet E ρ fam)}
theorem mini(h:Packet18 E ρ fam F g):
  Nonempty (Supply fam.labels (fieldJet E ρ fam) 540 235 540 (pocketRow k fam.labels (fieldJet E ρ fam) 540) Entry.pocketSum):=
 ⟨Entry.pocket_supply ρ fam (fun {z} hz=>h.fits z hz)⟩
theorem wide(h:Packet18 E ρ fam F g){b u s v:ℕ}(hb:b≤F.totalDegree)(hu:u≤Raw.index F)
  (hs:9280≤ s)(hv:199≤v)(hr:u=103→201≤v):
  naY8 k g.d (fieldJet E ρ fam) fam.labels b u s v:=by
 rcases h.quota with ⟨h₀,h₁⟩|⟨_,⟨h₀,h₁⟩|hm⟩
 · exact Or.inl ⟨by omega,by omega⟩
 · exact Or.inl ⟨by omega,by omega⟩
 obtain⟨X₁,Y₁,w,h₀,h₁,h₂,h₃,h₄⟩:=hm
 exact Or.inr ⟨X₁,Y₁,w,h₀,h₁,h₂,h₃,by omega,hv,h₄⟩
theorem paid(h:Packet18 E ρ fam F g){b u s v c:ℕ}(hb:b≤F.totalDegree)(hu:u≤Raw.index F)
  (he:(270≤c∧(v=62→275≤c)) ∨
   (48500≤c*(s/20)∧23500≤c*v∧(b≤97→u≤47→270≤c∧(v=62→275≤c)))):
  ∀B:Box (Fin 4),Pole.Budget B 120 (s/20) v c g.d (fieldJet E ρ fam) fam.labels:=by
 intro B
 rcases he with h'|⟨h₁,h₂,h₃⟩
 · exact Or.inl h'
 rcases h.quota with ⟨h₀,ha⟩ | ⟨⟨V,hV⟩,_⟩
 · exact Or.inl (h₃ (hb.trans h₀) (hu.trans ha))
 exact Or.inr ⟨h₁,47,by decide,h₂,V,hV⟩
end Packet18
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field E][Field k][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
 {H D:MvPolynomial Coord E}{B:Box Coord}
 {a w b u n s r t z l m κ ε p q:ℕ}{bs:List ShiftBand18}
 {fam:Family}{T S:Finset K}{y:K→ Coord→E}
def na1Y(b u:ℕ):ℕ→ℕ→ℕ→Bool
 | 0, 0, _ => Nat.ble (TaxSpeed.joccI 7619 3284 b u 0 0 (na4E 7619 3284 b u 0)) 268773315541487
 | r, t, z => Nat.ble (TaxSpeed.joccI 7619 3284 b u r t (na4E 7619 3284 b u z)) 268773315541487
def fee18(b u r t z:ℕ):ℕ:=
 if na1Y b u r t z then
  if b≤229∧15≤u∧u≤98 then naY5 u else 7745500000
 else 117879^2
theorem na1Y.sound(hb:0<b)(hu:0<u)(he:na1Y b u r t z):
  (occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum:=by
 rcases r with _ | r'
 · rcases t with _ | t'
   · simp only [na1Y, Nat.ble_eq, TaxSpeed.joccI_eq] at he
     change na2g 7619 3284 b u 0 0 0 ≤ 268773315541487 at he
     rw [na3j hb hu] at he
     have h0 : occupancy 7619 3284 b u 0 0 z 7619 = occupancy 7619 3284 b u 0 0 0 7619 := by
      simp only [occupancy, roomAt, Nat.mul_zero]
     rw [h0]
     refine lt_of_le_of_lt (Nat.cast_le.mpr he) ?_
     norm_num [midShortSum, Contact.Entry.shortSum]
   · simp only [na1Y, Nat.ble_eq, TaxSpeed.joccI_eq] at he
     change na2g 7619 3284 b u 0 (t'+1) z ≤ 268773315541487 at he
     rw [na3j hb hu] at he
     refine lt_of_le_of_lt (Nat.cast_le.mpr he) ?_
     norm_num [midShortSum, Contact.Entry.shortSum]
 · simp only [na1Y, Nat.ble_eq, TaxSpeed.joccI_eq] at he
   change na2g 7619 3284 b u (r'+1) t z ≤ 268773315541487 at he
   rw [na3j hb hu] at he
   refine lt_of_le_of_lt (Nat.cast_le.mpr he) ?_
   norm_num [midShortSum, Contact.Entry.shortSum]
def unit18:ℕ:=1000000000000
def na2u(x d:ℕ):=(x+d-1)/d
theorem na2u.mul(x d:ℕ)(hd:0<d):x≤d*na2u x d:=by
 have hh:=Nat.mod_lt (x+d-1) hd
 have he:=Nat.mod_add_div (x+d-1) d
 unfold na2u
 omega
def cut18(b u a w d:ℕ):=
 na2u (fee18 b u 0 0 0*netM18 (vRate u) b u (originRate b u) a w) (720*unit18*d)
def nan6(b u z:ℕ):=
 cut18 b u b u 2+cut18 b u 144500 63000 (z+1)
theorem cut18.bound(b u a w d:ℕ)(hd:0<d):
  bill18 b u (originRate b u) (fee18 b u 0 0 0) a w ≤
   (d:ℚ)*((unit18:ℚ)*cut18 b u a w d):=by
 have hh:fee18 b u 0 0 0*netM18 (vRate u) b u (originRate b u) a w ≤
   720*unit18*d*cut18 b u a w d:=na2u.mul _ _ (by unfold unit18;positivity)
 have he:=(Nat.cast_le (α:=ℚ)).mpr hh
 push_cast at he
 have hs:33*vRate u≤originRate b u:=le_max_left _ _
 rw[na3i (u:=u) hs] at he
 unfold bill18 costM
 unfold naV4 at he
 linarith only[he]
namespace Full
variable(h:Full fam y H b u T)
include h
theorem nju2(g:MidConcrete k fam y)
  (hR:PolyBox k m H)(hm:m≤1100000000):
  Nonempty (Priced18 H T y b u (originRate b u) (fee18 b u 0 0 0)):=by
 unfold fee18
 split
 · rename_i hh
   have h₀:=na1Y.sound h.degree_pos (lt_of_lt_of_le (by decide) h.low) hh
   have hx:=g.supply'.auxiliary (Prior.none _ _ _ _ 0)
    h.toTypeCap h.derivative (h.coprime (D:=1) (by simp)) (by decide) h₀
   have hx:=hx.subset h.inside
   split
   · rename_i hw
     exact h.nDx4 g hw.1 hw.2.1 hw.2.2 hR hm hx
   obtain⟨F,hF,hf,_,hs,hv⟩:=hx
   rw[Nat.cast_ofNat]
   exact h.nB1o g hR hm ⟨F,hF,hf.trans (by decide),hs,hv⟩
 rw[Nat.cast_pow,Nat.cast_ofNat]
 exact h.nu1U g.toMidSetup
theorem nc5H(g:MidConcrete k fam y)(hR:PolyBox k m H)(hm:m≤1100000000)
  (hh:unit18*nan6 b u z<T.card):
  Prior H fam.labels y 144500 63000 b u z:=by
 obtain⟨c⟩:=h.nju2 g hR hm
 apply h.nv5O c
 have he:=(Nat.cast_lt (α:=ℚ)).mpr hh
 unfold nan6 at he
 push_cast at he
 have hx:=cut18.bound b u b u 2 (by decide)
 have hz:=cut18.bound b u 144500 63000 (z+1) (by omega)
 rw[Nat.cast_add,Nat.cast_one] at hz
 rw[Nat.cast_ofNat] at hx
 refine lt_of_le_of_lt hz (mul_lt_mul_of_pos_left ?_ (by positivity))
 linarith only[he,hx]
end Full
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field E][Field k][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
 {H D:MvPolynomial Coord E}{B:Box Coord}
 {a w b u n s r t z l m κ ε p q:ℕ}{bs:List ShiftBand18}
 {fam:Family}{T S:Finset K}{y:K→ Coord→E}
theorem Full.ndq0(h:Full fam y H b u T)
  (g:MidConcrete k fam y)
  (hp:Prior D fam.labels y 144500 63000 r t z)(hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)(hm:m≤1100000000)
  (hn:0<n)(hs:40*b≤ s+40)
  (he:receipt18 (vRate u) b u r t z n b b s (fee18 b u r t z) κ ε p q bs):
  T.card<n:=by
 unfold fee18 at he
 split at he
 · rename_i hh
   have h₀:=na1Y.sound h.degree_pos (lt_of_lt_of_le (by decide) h.low) hh
   split at he
   · rename_i hw
     exact h.nDx2 g hp hd ha hR hm hw.1 hw.2.1 hw.2.2 h₀ hn hs he
   have H':=he.origin h.low h.small hs
   rw[Nat.cast_ofNat] at H'
   exact h.mid_afford g hp hd ha hR hm hn (.inr ⟨h₀,H'⟩)
 have H':=he.origin h.low h.small hs
 rw[Nat.cast_pow,Nat.cast_ofNat] at H'
 exact h.mid_plain g.toMidSetup hp hd ha hn H'
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
local notation "Coord" => Fin 4
local notation "jets" => fieldJet E ρ fam
variable{H D:MvPolynomial Coord E}{T:Finset K}
 {b u n s r t z l v c m ε:ℕ}{bs:List ShiftBand18}
def nb1u(v b u r t z n s f ε:ℕ)(bs:List ShiftBand18):=
 receipt18 v b u r t z (unit18*n) b b s f (netM18 v b u s b u) ε
  (max (144503*20*v) (63003*s)) (s*v) bs
def nc2P(b u r t z s v c:ℕ):=
 33*v≤ s∧188≤ s/20∧s/20≤588∧(v<76→s/20≤548) ∧
 (v=62∨v=76∨v=84∨95≤v)∧108≤c ∧
 na2g 540 235 b u r t z≤236120278 ∧
 ((2*(b-1)≤ s/20∧2*(u-3)+1≤v)∨(9280≤ s∧199≤v∧(u=103→201≤v))) ∧
 ((270≤c∧(v=62→275≤c)) ∨
  (48500≤c*(s/20)∧23500≤c*v∧(b≤97→u≤47→270≤c∧(v=62→275≤c))))
def naV3(b u r t z n s v c ε:ℕ)(bs:List ShiftBand18):=
 0<n∧(if c=0 then b≤251∧40*b≤ s+40 ∧
  nb1u (vRate u) b u r t z n s (fee18 b u r t z) ε bs
  else nc2P b u r t z s v c∧nb1u v b u r t z n s (nbm6 c) ε bs)
section
set_option maxRecDepth 48000
set_option maxHeartbeats 6500000
variable {A h d f κ L₀ p q k:ℕ}
-- Larger weighted degree or index can only remove monomials from each layer.
theorem nested18 {a w c d c' d' : ℕ} (hc : c ≤ c') (hd : d ≤ d') :
    Layers.debit a w c' d' ≤ Layers.debit a w c d := by
  unfold Layers.debit
  by_cases h : c' ≤ a ∧ d' ≤ w
  · rw [if_pos h,if_pos ⟨hc.trans h.1,hd.trans h.2⟩]
    apply Fintype.card_le_of_injective
      (Set.inclusion (show flat.region (a-c') (w-d') ⊆ flat.region (a-c) (w-d) from
        fun _ hx => ⟨hx.1.trans (Nat.sub_le_sub_left hc _),hx.2.trans (Nat.sub_le_sub_left hd _)⟩))
    exact Set.inclusion_injective _
  rw [if_neg h]
  exact Nat.zero_le _

theorem single33 {b u : ℕ} (hb : 0 < b) (hu : 33 ≤ u) (r t z : ℕ) :
    occupancy 540 235 b u r t z 540 ≤ occupancy 540 235 1 33 0 0 0 540 := by
  apply Finset.sum_le_sum
  intro i _
  unfold roomAt
  apply nested18
  · simpa only [Nat.mul_zero,zero_add] using
      (Nat.mul_le_mul_left (i+1) hb).trans (Nat.le_add_left _ ((i+1-z)*r))
  · simpa only [Nat.mul_zero,zero_add] using
      (Nat.mul_le_mul_left (i+1) hu).trans (Nat.le_add_left _ ((i+1-z)*t))
def rapidCount18(a w b u r t z:ℕ) :=
  if z=0 then
    let x := TaxSpeed.jtailI a w (b+r) (u+t) a
    (x.1-x.2)/864
  else TaxSpeed.joccI a w b u r t (na4E a w b u z)

theorem rapidCount18_eq (a w b u r t z : ℕ) :
    rapidCount18 a w b u r t z = na2g a w b u r t z := by
  unfold rapidCount18 na2g
  split
  · rename_i h
    subst z
    have ha := TaxSpeed.jtailI_eq a w (b+r) (u+t) a
    have hh : headI a w b u 0 = (0,0) := by rfl
    simp only [na4E,Nat.zero_min,occI,floorN,hh,Nat.zero_mul,Nat.sub_zero,plusN,Nat.zero_add]
    simp only [Census.amt] at ha
    omega
  rw [TaxSpeed.joccI_eq]

def shortCount18 (b u r t z : ℕ) :=
  (0<b ∧ 33≤u) ∨ rapidCount18 540 235 b u r t z ≤ 236120278

instance : Decidable (shortCount18 b u r t z) := by unfold shortCount18;infer_instance

theorem shortCount18_iff :
    shortCount18 b u r t z ↔ na2g 540 235 b u r t z ≤ 236120278 := by
  unfold shortCount18
  rw [rapidCount18_eq]
  refine ⟨?_,Or.inr⟩
  rintro (⟨hb,hu⟩|h)
  · rw [na3j hb (by omega : 0 < u)]
    refine (single33 hb hu r t z).trans ?_
    rw [←na3j (by decide : 0<1) (by decide : 0<33)]
    decide +kernel
  exact h
def rapidCentre18(A h k c z d f κ n:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=TaxSpeed.jcenterI h z g f q n
 A+b+2≤naL8∧TaxSpeed.jpremiumOK b (TaxSpeed.jpremI h z g n) (na6A A b κ d f) q d
instance:Decidable (rapidCentre18 A h k c z d f κ n):=by
 unfold rapidCentre18;dsimp only;infer_instance
def rapidProof18(A h k c z d f κ n l:ℕ)(bs:List ShiftBand18):=
 0<h∧0<k∧0<d∧0<f ∧
  (if bs.isEmpty then rapidCentre18 A h k c z d f κ n
   else naY1 naL8 A h k c z d f κ n 0 bs=true)
instance:Decidable (rapidProof18 A h k c z d f κ n l bs):=by unfold rapidProof18;infer_instance
def rapidReceipt18(v b u r t z n m L₀ s f κ ε p q:ℕ)(bs:List ShiftBand18):=
 let k:=netM18 v b u s b u
 let c:=netM18 v b u s r t
 let y:=netM18 v b u s 144503 63003
 0<b∧0<u∧0<ε∧0<f ∧
  33*v≤ s∧0<v∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*v ∧
  117879*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  rapidProof18 (rapidCount18 144500 63000 b u r t z) (netH18 v b u s) k c (y+ε+z*c) (720*n) f κ (TaxSpeed.jdepthBound 144500 r z L₀) m bs
instance:Decidable (rapidReceipt18 v b u r t z n m L₀ s f κ ε p q bs):=by
 unfold rapidReceipt18;dsimp only;infer_instance
def rapidBase18(v b u r t z n s f ε:ℕ)(bs:List ShiftBand18):=
 rapidReceipt18 v b u r t z (unit18*n) b b s f (netM18 v b u s b u) ε
  (max (144503*20*v) (63003*s)) (s*v) bs
def rapidTest18(b u r t z s v c:ℕ):=
 33*v≤ s∧188≤ s/20∧s/20≤588∧(v<76→s/20≤548) ∧
 (v=62∨v=76∨v=84∨95≤v)∧108≤c ∧
 shortCount18 b u r t z ∧
 ((2*(b-1)≤ s/20∧2*(u-3)+1≤v)∨(9280≤ s∧199≤v∧(u=103→201≤v))) ∧
 ((270≤c∧(v=62→275≤c)) ∨
  (48500≤c*(s/20)∧23500≤c*v∧(b≤97→u≤47→270≤c∧(v=62→275≤c))))
def rapidClaim18(b u r t z n s v c ε:ℕ)(bs:List ShiftBand18):=
 0<n∧(if c=0 then b≤251∧40*b≤ s+40 ∧
  rapidBase18 (vRate u) b u r t z n s (fee18 b u r t z) ε bs
  else rapidTest18 b u r t z s v c∧rapidBase18 v b u r t z n s (nbm6 c) ε bs)
instance:Decidable (rapidClaim18 b u r t z n s v c ε bs):=by
 unfold rapidClaim18 rapidTest18 rapidBase18;infer_instance
private def jpremOKB(b p t q d:ℕ):Bool:=
 Nat.ble p t || Nat.ble (p * p * q) (4 * b * t * d)
private theorem jpremOKB_iff(b p t q d:ℕ):jpremOKB b p t q d=true ↔ TaxSpeed.jpremiumOK b p t q d:=by
 unfold jpremOKB TaxSpeed.jpremiumOK
 simp only [Bool.or_eq_true,Nat.ble_eq]
 have hp2 : Nat.pow p 2 = p * p := by change p ^ 2 = p * p; ring
 rw [hp2]; rfl
private def rapidCentreB(A h k c z d f κ n:ℕ):Bool:=
 let g:=k + c
 let q:=c * f + d
 TaxSpeed.atomN (TaxSpeed.jcenterI h z g f q n) fun b=>
 Nat.ble (A + b + 2) naL8 &&
 jpremOKB b (TaxSpeed.jpremI h z g n) (na6A A b κ d f) q d
private theorem rapidCentreB_iff(A h k c z d f κ n:ℕ):
  rapidCentreB A h k c z d f κ n=true ↔ rapidCentre18 A h k c z d f κ n:=by
 simp only [rapidCentreB,rapidCentre18,TaxSpeed.atomN_eq,Bool.and_eq_true,Nat.ble_eq,jpremOKB_iff]
private def rapidProofB(A h k c z d f κ n:ℕ)(bs:List ShiftBand18):Bool:=
 Nat.blt 0 h && Nat.blt 0 k && Nat.blt 0 d && Nat.blt 0 f &&
 (bif bs.isEmpty then rapidCentreB A h k c z d f κ n
  else naY1 naL8 A h k c z d f κ n 0 bs)
private theorem rapidProofB_iff(A h k c z d f κ n l:ℕ)(bs:List ShiftBand18):
  rapidProofB A h k c z d f κ n bs=true ↔ rapidProof18 A h k c z d f κ n l bs:=by
 unfold rapidProofB rapidProof18
 cases hbs : bs.isEmpty <;>
  simp only [cond_true,cond_false,Bool.false_eq_true,ite_true,ite_false,Bool.and_eq_true,Nat.blt_eq,rapidCentreB_iff,and_assoc]
private def rapidBaseB(v b u r t z n s f ε:ℕ)(bs:List ShiftBand18):Bool:=
 TaxSpeed.atomN f fun f=>
 TaxSpeed.atomN (netM18 v b u s b u) fun k=>
 TaxSpeed.atomN (netM18 v b u s r t) fun c=>
 TaxSpeed.atomN (netM18 v b u s 144503 63003) fun y=>
 let d:=720 * (unit18 * n)
 let kf:=k * f
 let p:=bif Nat.ble (144503 * 20 * v) (63003 * s) then 63003 * s else 144503 * 20 * v
 let q:=s * v
 Nat.blt 0 b && Nat.blt 0 u && Nat.blt 0 ε && Nat.blt 0 f &&
 Nat.ble (33 * v) s && Nat.blt 0 v &&
 Nat.blt 0 q && Nat.ble (144503 * 20 * q) (p * s) && Nat.ble (63003 * q) (p * v) &&
 Nat.ble (117879 * y * p * (bif Nat.ble (6 * d + 3 * k * f) (12 * d + kf) then 6 * d + 3 * k * f else 12 * d + kf))
   (ε * ε * f * (q * 6 * f)) &&
 TaxSpeed.atomN (rapidCount18 144500 63000 b u r t z) fun A=>
 TaxSpeed.atomN (netH18 v b u s) fun h=>
 rapidProofB A h k c (y + ε + z * c) d f k (TaxSpeed.jdepthBound 144500 r z b) bs
private theorem rapidBaseB_iff(v b u r t z n s f ε:ℕ)(bs:List ShiftBand18):
  rapidBaseB v b u r t z n s f ε bs=true ↔ rapidBase18 v b u r t z n s f ε bs:=by
 unfold rapidBaseB rapidBase18 rapidReceipt18
 simp only [TaxSpeed.atomN_eq,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,rapidProofB_iff (l := b)]
 have hmax : ∀ x y : ℕ, (bif Nat.ble x y then y else x) = max x y := by
   intro x y; by_cases h : x ≤ y
   · rw [Nat.ble_eq.mpr h, cond_true, max_eq_right h]
   · have hf : Nat.ble x y = false := by rw [Bool.eq_false_iff]; change ¬(Nat.ble x y = true); rw [Nat.ble_eq]; exact h
     rw [hf, cond_false, max_eq_left (Nat.le_of_not_ge h)]
 have hmin : ∀ x y : ℕ, (bif Nat.ble x y then x else y) = min x y := by
   intro x y; by_cases h : x ≤ y
   · rw [Nat.ble_eq.mpr h, cond_true, min_eq_left h]
   · have hf : Nat.ble x y = false := by rw [Bool.eq_false_iff]; change ¬(Nat.ble x y = true); rw [Nat.ble_eq]; exact h
     rw [hf, cond_false, min_eq_right (Nat.le_of_not_ge h)]
 rw [hmax, hmin]
 simp only [Nat.pow_two, and_assoc, le_refl, true_and]
private def rapidTestB(b u r t z s v c:ℕ):Bool:=
 TaxSpeed.atomN (s / 20) fun s20=>
 Nat.ble (33 * v) s && Nat.ble 188 s20 && Nat.ble s20 588 &&
 (bif Nat.blt v 76 then Nat.ble s20 548 else true) &&
 (Nat.beq v 62 || Nat.beq v 76 || Nat.beq v 84 || Nat.ble 95 v) &&
 Nat.ble 108 c &&
 decide (shortCount18 b u r t z) &&
 ((Nat.ble (2 * (b - 1)) s20 && Nat.ble (2 * (u - 3) + 1) v) ||
  (Nat.ble 9280 s && Nat.ble 199 v && (bif Nat.beq u 103 then Nat.ble 201 v else true))) &&
 ((Nat.ble 270 c && (bif Nat.beq v 62 then Nat.ble 275 c else true)) ||
  (Nat.ble 48500 (c * s20) && Nat.ble 23500 (c * v) &&
   (bif Nat.ble b 97 && Nat.ble u 47 then Nat.ble 270 c && (bif Nat.beq v 62 then Nat.ble 275 c else true) else true)))
private theorem rapidTestB_iff(b u r t z s v c:ℕ):
  rapidTestB b u r t z s v c=true ↔ rapidTest18 b u r t z s v c:=by
 unfold rapidTestB rapidTest18
 simp only [TaxSpeed.atomN_eq]
 have himp : ∀ (p q : Bool), (bif p then q else true) = true ↔ (p = true → q = true) := by
   intro p q; cases p <;> cases q <;> decide
 simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,himp,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,and_assoc,or_assoc,and_imp]
def rapidAccept18(b u r t z n s v c ε:ℕ)(bs:List ShiftBand18):Bool:=
 Nat.blt 0 n &&
 (bif Nat.beq c 0 then
   Nat.ble b 251 && Nat.ble (40 * b) (s + 40) &&
   rapidBaseB (vRate u) b u r t z n s (fee18 b u r t z) ε bs
  else rapidTestB b u r t z s v c && rapidBaseB v b u r t z n s (nbm6 c) ε bs)
theorem rapidAccept18_iff : rapidAccept18 b u r t z n s v c ε bs=true ↔ naV3 b u r t z n s v c ε bs:=by
 unfold rapidAccept18
 by_cases hc : c = 0
 · rw [Nat.beq_eq.mpr hc, cond_true]
   simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,rapidBaseB_iff,naV3,if_pos hc,nb1u,rapidBase18,receipt18,rapidReceipt18,na3y,rapidProof18,na3x,rapidCentre18,shortCount18_iff,rapidCount18_eq,TaxSpeed.jcenterI_eq,TaxSpeed.jpremI_eq,TaxSpeed.jpremiumOK_eq,TaxSpeed.jdepthBound_eq,and_assoc]
 · have hcf : Nat.beq c 0 = false := by rw [Bool.eq_false_iff]; change ¬(Nat.beq c 0 = true); rw [Nat.beq_eq]; exact hc
   rw [hcf, cond_false]
   simp only [Bool.and_eq_true,Nat.blt_eq,rapidTestB_iff,rapidBaseB_iff,naV3,if_neg hc,nc2P,rapidTest18,nb1u,rapidBase18,receipt18,rapidReceipt18,na3y,rapidProof18,na3x,rapidCentre18,shortCount18_iff,rapidCount18_eq,TaxSpeed.jcenterI_eq,TaxSpeed.jpremI_eq,TaxSpeed.jpremiumOK_eq,TaxSpeed.jdepthBound_eq,and_assoc]
instance:Decidable (naV3 b u r t z n s v c ε bs):=
 decidable_of_iff (rapidAccept18 b u r t z n s v c ε bs=true) rapidAccept18_iff
end
theorem Packet18.quote{env:MidConcrete k fam jets}(h:Packet18 E ρ fam F env)
  (hp:Prior D fam.labels jets 144500 63000 r t z)(hD:∀x∈T,eval (jets x) D≠0)
  (hX:Incidence fam jets H b u T)(hi:3∈H.vars)(ha:Accessible (Ideal.span {H}))
  (hb:b≤F.totalDegree)(hu:u≤Raw.index F)
  (hR:PolyBox k m H)(hm:m≤1100000000)
  (he:naV3 b u r t z n s v c ε bs):
  T.card≤unit18*n:=by
 have hn:0<unit18*n:=Nat.mul_pos (by decide) he.1
 have hb':=hb.trans h.seed.low
 have hu':=hu.trans h.seed.thin
 have hd:=active_partial (hX.degree.le.trans_lt (hb'.trans_lt (by decide:303<2130706433))) hi
 obtain⟨_,ht⟩:=he
 split at ht
 · obtain⟨hsmall,hs,hr⟩:=ht
   have hf:Full fam jets H b u T:=⟨hX,hi,hsmall⟩
   exact(hf.ndq0 env hp hD ha hR hm hn hs hr).le
 obtain⟨⟨hs,hlo,hhi,htight,hv,hc,haux,hm₀,hpo⟩,hr⟩:=ht
 have hpos:0<u:=lt_of_lt_of_le (by decide:0<3) (hX.mem_index hi)
 rw[na3j hX.degree_pos hpos] at haux
 have hx:(occupancy 540 235 b u r t z 540:ℚ)<Entry.pocketSum:=
  lt_of_le_of_lt (Nat.cast_le.mpr haux) (by norm_num[Entry.pocketSum])
 have hmode:naY8 k env.d jets fam.labels b u s v:=by
  rcases hm₀ with h₀|⟨h₀,h₁,h₂⟩
  · exact .inl h₀
  exact h.wide hb hu h₀ h₁ h₂
 obtain⟨mini⟩:=h.mini
 exact(nem9 env mini hp hD hX hi hb' hu' hd ha hR hm hx
  ⟨hs,hlo,hhi,htight,hv,hc⟩ (hmode.sub hX.inside)
  (fun B=>(h.paid (s:=s) (v:=v) (c:=c) hb hu hpo B).sub hX.inside) hn hr).le
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{H G:Form k}{env:MidConcrete k fam (fieldJet E ρ fam)}
structure Minimal18(E:Type) [Field E] [Algebra (Polynomial k) E]
  (ρ:K →+* k)(fam:Family)(F:Form k)
  (env:MidConcrete k fam (fieldJet E ρ fam)):Prop extends Packet18 E ρ fam F env where
 least:∀G:Form k,Packet18 E ρ fam G env→F.totalDegree≤G.totalDegree
theorem Packet18.minimize(h:Packet18 E ρ fam F env):∃G:Form k,Minimal18 E ρ fam G env:=by
 have h₀:∃n, ∃G:Form k,Packet18 E ρ fam G env∧G.totalDegree=n:=
  ⟨_,F,h,rfl⟩
 obtain⟨G,hg,hn⟩:=Nat.find_spec h₀
 refine⟨G,hg,fun P hp=> ?_⟩
 rw[hn]
 exact Nat.find_min' h₀ ⟨P,hp,rfl⟩
theorem Packet18.replace(h:Packet18 E ρ fam F env)
  (hn:G≠0)(hb:G.totalDegree≤F.totalDegree)(hu:Raw.index G≤Raw.index F)
  (ht:altitude 132145 G≤altitude 132145 F)
  (hv:∀z∈fam.labels,eval (jets z) (toE G)=0):
  Packet18 E ρ fam G env:=by
 refine⟨h.count,h.chord,h.fits,
  ⟨hn,hb.trans h.seed.low,hu.trans h.seed.thin,ht.trans_lt h.seed.head,hv⟩,?_⟩
 rcases h.quota with ⟨a,b⟩|⟨p,⟨a,b⟩|w⟩
 · exact .inl ⟨hb.trans a,hu.trans b⟩
 · exact .inr ⟨p,.inl ⟨hb.trans a,hu.trans b⟩⟩
 exact .inr ⟨p,.inr w⟩
namespace Minimal18
variable(h:Minimal18 E ρ fam F env)
include h
theorem regular(a:Atom F H)(hi:3∈(toE H).vars):
  ∃z∈hits fam jets H,eval (jets z) (pderiv 3 (toE H))≠0:=by
 have hdeg:=(degree_factor h.seed.ne a.divides).trans h.seed.low
 have hd:=active_partial ((base_degree (E:=E) H).le.trans_lt
  (hdeg.trans_lt (by decide:303<2130706433))) hi
 have hd':=partial_degree 3 hd
 rw[pderiv_map] at hd hd'
 rw[base_degree,base_degree] at hd'
 have hd₀:pderiv 3 H≠0:=by
  intro hh
  exact hd (by rw[hh,map_zero])
 have hw:WeightCap Fin.val (Raw.index H) (toE H):=
  cap_equiv.mp ((base_index (E:=E) H).le)
 have hu:Raw.index (pderiv 3 H)≤Raw.index H:=by
  rw[←base_index (E:=E),←pderiv_map]
  exact cap_equiv.mpr ((hw.pd 3).mono (Nat.sub_le ..))
 by_contra! hx
 obtain⟨J,hJ⟩:=a.divides
 have h₀:=h.seed.ne
 rw[hJ] at h₀
 have hj:=right_ne_zero_of_mul h₀
 have hv (z) (hz:z∈fam.labels):eval (jets z) (toE (pderiv 3 H*J))=0:=by
  have hh:=h.seed.vanishes z hz
  rw[hJ,map_mul,map_mul,mul_eq_zero] at hh
  rw[map_mul,map_mul,mul_eq_zero,←pderiv_map]
  exact hh.imp_left (fun he=>hx z (mem_filter.mpr ⟨hz,he⟩))
 have hb:(pderiv 3 H*J).totalDegree<F.totalDegree:=by
  rw[totalDegree_mul_of_isDomain hd₀ hj,hJ,totalDegree_mul_of_isDomain a.prime.ne_zero hj]
  omega
 apply hb.not_ge
 refine h.least _ (h.replace (mul_ne_zero hd₀ hj) hb.le ?_ ?_ hv)
 · rw[index_mul hd₀ hj,hJ,index_mul a.prime.ne_zero hj]
   exact Nat.add_le_add_right hu _
 rw[altitude_mul hd₀ hj,hJ,altitude_mul a.prime.ne_zero hj]
 exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans (partial_height 3 hd₀ 132145)) _
theorem accessible(a:Atom F H)(hi:3∈(toE H).vars):
  Accessible (Ideal.span {toE H}):=by
 obtain⟨z,hz,hz'⟩:=h.regular a hi
 have hp:=(a.typeCap (E:=E)).prime
 refine⟨Ideal.isPrime_span_singleton_of_prime hp,⟨_,hp.ne_zero,rfl⟩,E,
  inferInstance,inferInstance,jets z,?_⟩
 rw[Ideal.map_span,Set.image_singleton]
 have he:MvPolynomial.map (algebraMap E E) (toE H)=toE H:=by
  ext a
  rw[coeff_map]
  rfl
 rw[he]
 exact marked hp (mem_filter.mp hz).2 hz'
end Minimal18
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{H G:Form k}{env:MidConcrete k fam (fieldJet E ρ fam)}
 {S A:Finset (Form k)}{y:K→ Coord→E}
def nac3(S:Finset (Form k)):= ∑H∈S,H.totalDegree
def nab6(S:Finset (Form k)):= ∑H∈S,Raw.index H
structure Pack18(fam:Family) (y:K→ Coord→E) (F:Form k) (S:Finset (Form k)):Prop where
 atom:∀H∈S,Atom F H
 disjoint:∀H∈S, ∀G∈S,H≠G→IsRelPrime (toE H) (toE G)
 divides:(∏H∈S,H)∣F
 degree:nac3 S≤F.totalDegree
 order:nab6 S≤Raw.index F
 coverage:∀T⊆fam.labels,(locus y T F).card≤F.totalDegree + ∑H∈S,(locus y T H).card
theorem nbn7(hf:F≠0)(hi:Set.InjOn (fun z=>y z 0) (fam.labels:Set K)):
  ∃S:Finset (Form k),Pack18 fam y F S:=by
 induction F using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact False.elim (hf rfl)
 | h₂ F hu=>
  refine⟨∅,by simp,by simp,by simp,by simp[nac3],by simp[nab6],?_⟩
  intro T _
  simp[locus_unit hu]
 | h₃ F H hF hp ih=>
  obtain⟨S,hS⟩:=ih hF
  have he:=totalDegree_mul_of_isDomain hp.ne_zero hF
  have hu:=index_mul hp.ne_zero hF
  have atom (G) (hg:G∈S):Atom (H*F) G:=
   ⟨(hS.atom G hg).prime,(hS.atom G hg).divides.trans (dvd_mul_left ..),(hS.atom G hg).positive⟩
  by_cases skip:Raw.index H=0∨H∣F
  · refine⟨S,atom,hS.disjoint,hS.divides.trans (dvd_mul_left ..),
     hS.degree.trans (by omega),hS.order.trans (by omega),?_⟩
    intro T ht
    have h₀:=hS.coverage T ht
    rw[locus_mul]
    rcases skip with hz|⟨Q,hq⟩
    · have hb:(locus y T H).card≤H.totalDegree:=locus_zero hp hz (hi.mono ht)
      exact(card_union_le ..).trans (by omega)
    have hs:locus y T H⊆locus y T F:=by
     rw[hq,locus_mul]
     exact subset_union_left
    rw[union_eq_right.mpr hs]
    omega
  push Not at skip
  have ha:Atom (H*F) H:=⟨hp,dvd_mul_right ..,Nat.pos_of_ne_zero skip.1⟩
  have hn:H∉S:=fun hm=>skip.2 (hS.atom H hm).divides
  have hpair (G) (hg:G∈S):IsRelPrime (toE H) (toE G):=by
   apply(ha.typeCap (E:=E)).prime.irreducible.isRelPrime_iff_not_dvd.mpr
   intro hd
   exact skip.2 (((local_dvd hp ha.degree_pos).mp hd).trans (hS.atom G hg).divides)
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
  · rw[nac3,sum_insert hn,he]
    exact Nat.add_le_add_left hS.degree _
  · rw[nab6,sum_insert hn,hu]
    exact Nat.add_le_add_left hS.order _
  intro T ht
  have h₀:=hS.coverage T ht
  rw[locus_mul,sum_insert hn]
  exact(card_union_le ..).trans (by omega)
theorem Packet18.pack(h:Packet18 E ρ fam F env):
  ∃S:Finset (Form k),Pack18 fam jets F S:=
 nbn7 h.seed.ne env.jets.values
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{H G:Form k}{env:MidConcrete k fam (fieldJet E ρ fam)}
 {S A:Finset (Form k)}{y:K→ Coord→E}
variable{D:Form k}{z:ℕ}
theorem Packet18.box(h:Packet18 E ρ fam F env)(a:Atom F H):
  PolyBox k (225*178295) (toE H):=
 polyBox_map (altitude_iff.mp ((altitude_factors _ h.seed.ne a.divides).trans h.seed.head.le))
def Rich18(fam:Family)(y:K→ Coord→E)(z:ℕ)(H:Form k):Prop:=
 3∈(toE H).vars∧H.totalDegree≤251 ∧
  unit18*nan6 H.totalDegree (Raw.index H) z<(hits fam y H).card
theorem Packet18.prior(h:Packet18 E ρ fam F env)(a:Atom F H)
  (hr:Rich18 fam jets z H):
  Prior (toE H) fam.labels jets 144500 63000 H.totalDegree (Raw.index H) z:=by
 have hh:Full fam jets (toE H) H.totalDegree (Raw.index H) (hits fam jets H):=
  ⟨⟨a.typeCap,filter_subset _ _,card_pos.mp ((Nat.zero_le _).trans_lt hr.2.2),
  fun _ hx=>(mem_filter.mp hx).2⟩,hr.1,hr.2.1⟩
 exact hh.nc5H env (h.box a) (by decide) hr.2.2
def prod18(S:Finset (Form k)):= ∏H∈S,H
theorem Pack18.prior(p:Pack18 fam jets F S)(h:Packet18 E ρ fam F env)(hs:A⊆S)
  (hr:∀H∈A,Rich18 fam jets z H):
  Prior (toE (prod18 A)) fam.labels jets 144500 63000 (nac3 A) (nab6 A) z:=by
 rw[prod18,map_prod,nac3,nab6]
 exact Prior.nb06 (fun H hH=>h.prior (p.atom H (hs hH)) (hr H hH))
  (fun H hH G hG=>p.disjoint H (hs hH) G (hs hG))
theorem Pack18.limit(p:Pack18 fam jets F S)(h:Packet18 E ρ fam F env)(hs:A⊆S)
  (hr:∀H∈A,Rich18 fam jets 400 H):nab6 A≤32:=by
 apply env.toMidSetup.na6R (p.prior h hs hr)
 rw[nab6,nac3,mul_sum]
 exact sum_le_sum fun H _=>index_le_degree H
theorem na52(fam:Family)(y:K→ Coord→E)(S:Finset (Form k)):
  (hits fam y (prod18 S)).card≤ ∑H∈S,(hits fam y H).card:=by
 unfold prod18 hits
 induction S using Finset.induction_on with
 | empty=>simp[locus]
 | @insert H S hn ih=>
  rw[prod_insert hn,locus_mul,sum_insert hn]
  exact(card_union_le ..).trans (Nat.add_le_add_left ih _)
theorem nc62(fam:Family)(y:K→ Coord→E)(h:H∣D):
  sites fam y D H= ∅ := by
 obtain⟨G,rfl⟩:=h
 apply eq_empty_of_forall_notMem
 intro x hx
 obtain⟨⟨_,hz⟩,hx⟩:=site_mem.mp hx
 exact hz (by rw[map_mul,map_mul,hx,zero_mul])
theorem Pack18.partition(p:Pack18 fam jets F S)(h:Packet18 E ρ fam F env)(hs:A⊆S):
  fam.labels.card≤F.totalDegree+(∑H∈A,(hits fam jets H).card) +
   ∑H∈S \ A,(sites fam jets (prod18 A) H).card:=by
 let D:=prod18 A
 have hc:=p.coverage (Raw.rest fam jets D) (filter_subset _ _)
 have he:locus jets (Raw.rest fam jets D) F=Raw.rest fam jets D:=
  filter_true_of_mem (fun z hz=>h.seed.vanishes z (mem_filter.mp hz).1)
 rw[he] at hc
 have hh:(∑H∈A,(sites fam jets D H).card)=0:=by
  refine sum_eq_zero fun H hH=> ?_
  have hdv:H∣D:=Finset.dvd_prod_of_mem id hH
  rw[nc62 fam jets hdv,card_empty]
 have hx:=sum_sdiff hs (f:=fun H=>(sites fam jets D H).card)
 rw[hh,add_zero] at hx
 have hd:=na52 fam jets A
 have hm:=Raw.sum_rest fam jets D
 change _≤_ + ∑H∈S,(sites fam jets D H).card at hc
 change (hits fam jets D).card≤_ at hd
 have hc':(Raw.rest fam jets D).card≤F.totalDegree +
   ∑H∈S \ A,(sites fam jets D H).card:=
  hc.trans_eq (congrArg (F.totalDegree + ·) hx.symm)
 rw[←hm]
 exact(Nat.add_le_add hd hc').trans_eq (by dsimp[D];omega)
end Aster71.Contact
end
end
