import ProximityPrize.SubmissionLower.Arc014
import Mathlib.RingTheory.Polynomial.Resultant.Basic
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{b s v l k n r t:ℕ}
 {G:MvPolynomial Coord E}{P I:Ideal (MvPolynomial Coord E)}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
structure Trace(B:Box Coord) (P:Ideal (MvPolynomial Coord E))
  (T:Finset K)(j:K→ Coord→E)(l s v r:ℕ):Prop where
 prime:P.IsPrime
 dim_eq:dim P=1
 speeds:Speeds B l s v
 inj:Set.InjOn j (T:Set K)
 sites:∀z∈T,j z∈zeroLocus E P
 excess:¬ Cap (load P T j (fun _=>1)) 1 ((r:ℚ)/l*coeff (B.chart E) P 1)
theorem Trace.contains(h:Trace B P T j l s v r)
  (hg:Tariff B s v G k)(ht:0<t)(hk:k≤t*r)
  (hv:∀z∈T,G∈thick (j z) t):G∈P:=by
 by_contra hne
 apply h.excess
 have ha:=hg.allowed h.speeds.pos h.speeds.horizontal h.speeds.vertical
 have hc:=curve_cut (v:=fun _=>t*1) h.inj h.prime h.dim_eq hne ha
  (fun z hz=>Ideal.mem_sup_right (by simpa using hv z hz))
 rw[load_scale (w:=fun _=>1)] at hc
 refine cap_cancel hc ht ?_
 rw[←mul_assoc,←mul_div_assoc,←Nat.cast_mul]
 exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
  (Nat.cast_le.mpr hk) (by positivity)) (coeff_nonneg h.dim_eq.le)
theorem Trace.still(h:Trace B P T j l s v r)
  (hg:Tariff B s v G k)(ht:0<t)(hk:k+n≤t*r)
  (hv:∀z∈T,G∈thick (j z) t)(hd:∀z∈T,Tangent D (thick (j z) t))
  (step:∀{a f},Tariff B s v f a→Tariff B s v (D f) (a+1)):
  Still D P n G:=by
 intro i hi
 have hu:Tariff B s v (D^[i] G) (k+i):=by
  clear hi
  induction i with
  | zero=>exact hg
  | succ i ih=>rw[Function.iterate_succ_apply'];exact step ih
 exact h.contains hu ht (by omega) (fun z hz=>(hd z hz).still (hv z hz) n i hi)
theorem Trace.impose(h:Trace B P T j l s v r)(hc:Controlled B D T j s v)
  (hg:G∈P)(he:G.totalDegree≤k*s)(hv:3*G.totalDegree≤k*v)
  (hn:k+n≤r):Still D P n G:=by
 have ha:Tariff B s v G k:=by
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total he
  rw[h.speeds.second]
  apply(weight_ordinary (k:=3) (by intro i;omega) G).mono
  rwa[mul_comm]
 exact h.still ha (t:=1) (by decide) (by simpa using hn)
  (fun z hz=>thick_one.mpr (h.sites z hz G hg)) hc.samples hc.deriv
theorem trace_tangent[CharP E 2130706433]
  (hi:I.IsPrime)(hd:dim I=2)(hip:I≤P)
  (hp:P.IsPrime)(he:dim P=1)(ht:Tangent D I)
  (hg:G∉I)(hs:Still D P n G)(hn:n<2130706433)
  (hc:(G.totalDegree:ℚ)*affineDegree I<n*affineDegree P):Tangent D P:=by
 have ha:I⊔Ideal.span {G}≤Still.ideal D P n:=
  sup_le (fun _ h=>ht.inside hip h n) ((Ideal.span_singleton_le_iff_mem _).mpr hs)
 have hu:dim (I⊔Ideal.span {G})≤1:=(cut_drop hi hg).trans_eq (by rw[hd])
 apply Tangent.of_budget (B:=ordinary E Coord) hp hn hu ha
 refine(coeff_principal hi hd hg (show(ordinary E Coord).lifts G G.totalDegree
  from ⟨G,le_rfl,rfl⟩)).trans_lt ?_
 rw[ordinary_coeff hd,ordinary_coeff he] at hc
 norm_num[Nat.factorial] at hc ⊢
 linarith only[hc]
end Aster71
end
end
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
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure Stable(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:Rate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E)(limit:ℕ:=50000):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) limit
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₁:(scalarMotion d Q).Small B.S s
 speed₂:(scalarMotion d Q).Small B.T v
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).check d basis ι u n r.x∈P
theorem Stable.reconstruct{limit:ℕ}(h:Stable P T basis ι u d j n r B l s v Q limit)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤49584)(hn₀:49000≤limit):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (Reconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₀:1≤((r.c+1:ℚ)/l)*((limit:ℚ)/l):=by
  rw[div_mul_div_comm,le_div_iff₀ (by positivity),one_mul]
  have hc:=hr.bounds.2.2.2.1
  exact_mod_cast (Nat.mul_le_mul ht ht).trans ((by decide:49584*49584≤95000*49000).trans
   (Nat.mul_le_mul (by omega) hn₀))
 have hm:=h.heavy.moving h₀ h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
theorem scale_short(c r l q v:ℕ)(L C₀:ℚ)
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
theorem Stable.closed{limit:ℕ}(h:Stable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R limit)
  (ht:49000≤limit)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1):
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
 apply scale_short _ _ _ q _ _ _ hc ht hl' hq hv hp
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
set_option linter.all false
set_option Elab.async false
-- The point-product argument follows Dew71.curve_section_bound.
/- AtlasDewExpand71 -/
section SurfaceSectionProof
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open Module Submodule
open scoped Classical Pointwise
variable{E L:Type} [Field E][CommRing L][IsDomain L][Algebra E L]
variable{A B D:Submodule E L}{f:L →ₐ[E] E}
theorem stable_constants(f:L →ₐ[E] E)[Module.Finite E A][Module.Finite E B]
  (ha:1∈A)(h:∀x∈A, ∀y∈B,x*y∈A):
  finrank E B≤1:=by
 have hg:Function.Injective (f.toLinearMap.domRestrict B):=by
  apply(injective_iff_map_eq_zero _).mpr
  rintro ⟨x,hx⟩ hx₀
  change f x=0 at hx₀
  apply Subtype.ext
  change x=0
  by_contra hn
  let g:=LinearMap.mulLeft E x
  have hi:Function.Injective g:=fun _ _ he=>mul_left_cancel₀ hn he
  have hl:A.map g≤A:=by
   rintro _ ⟨z,hz,rfl⟩
   change x*z∈A
   rw[mul_comm];exact h z hz x hx
  have he:=Submodule.eq_of_le_of_finrank_le hl
   (Submodule.equivMapOfInjective g hi A).finrank_eq.le
  obtain⟨u,_,hu⟩:=show(1:L)∈A.map g from he.symm ▸ ha
  change x*u=1 at hu
  have hh:=congrArg f hu
  rw[map_mul,hx₀,zero_mul,map_one] at hh
  exact zero_ne_one hh
 simpa using LinearMap.finrank_le_finrank_of_injective hg
theorem rank_exchange(z:L)(hz:z≠0)[Module.Finite E A][Module.Finite E B]:
  finrank E ↥(A⊔B.map (LinearMap.mulLeft E z)) +
    finrank E ↥(B⊓A.comap (LinearMap.mulLeft E z))=finrank E A+finrank E B:=by
 let g:=LinearMap.mulLeft E z
 have hi:Function.Injective g:=fun _ _ he=>mul_left_cancel₀ hz he
 have he:(B⊓A.comap g).map g=A⊓B.map g:=by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    exact⟨hy',_,hy,rfl⟩
  rintro ⟨hx,y,hy,rfl⟩
  exact⟨y,⟨hy,hx⟩,rfl⟩
 rw[(Submodule.equivMapOfInjective g hi (B⊓A.comap g)).finrank_eq,he,
  Submodule.finrank_sup_add_finrank_inf_eq,(Submodule.equivMapOfInjective g hi B).finrank_eq]
end Aster71.Trace
end
end SurfaceSectionProof
/- AtlasDewKemperman71 -/
noncomputable section
namespace Aster71.Trace
set_option backward.isDefEq.respectTransparency false
open Module Submodule
open scoped Classical Pointwise
variable{E L:Type} [Field E][CommRing L][IsDomain L][Algebra E L]
variable{A B D:Submodule E L}{f:L →ₐ[E] E}
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
theorem point_product(f:L →ₐ[E] E)[Module.Finite E D]
  [Module.Finite E A][Module.Finite E B](ha:(1:L)∈A)(hb:(1:L)∈B)
  (h:∀x∈A, ∀y∈B,x*y∈D):
  finrank E A+finrank E B≤finrank E D+1:=by
 generalize hn:finrank E B=n
 induction n using Nat.strong_induction_on generalizing A B with
 | ind n ih=>
  have ht:A≤D:=fun x hx=>by simpa only[mul_one] using h x hx 1 hb
  by_cases he:∀x∈A, ∀y∈B,x*y∈A
  · rw[←hn]
    exact Nat.add_le_add (Submodule.finrank_mono ht) (stable_constants f ha he)
  push Not at he
  obtain⟨z,hz,b,hb',hzb⟩:=he
  have hz':z≠0:=by rintro rfl;simp at hzb
  let g:=LinearMap.mulLeft E z
  let U:=A⊔B.map g
  let V:=B⊓A.comap g
  have hv:V≤B:=inf_le_left
  have hs:finrank E V<n:=by
   rw[←hn]
   by_contra! hh
   have hx:b∈V:=(Submodule.eq_of_le_of_finrank_le hv hh).symm ▸ hb'
   exact hzb hx.2
  have hw:(1:L)∈U:=(show A≤U from le_sup_left) ha
  have hw':(1:L)∈V:=⟨hb,by change z*1∈A;simpa using hz⟩
  have hh (x) (hx:x∈U) (y) (hy:y∈V):x*y∈D:=by
   obtain⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hx
   change (p+z*q)*y∈D
   rw[add_mul,mul_right_comm z q y]
   exact D.add_mem (h p hp y hy.1) (h (z*y) hy.2 q hq)
  have h₁:=ih _ hs hw hw' hh rfl
  have h₂:finrank E U+finrank E V=finrank E A+finrank E B:=rank_exchange z hz'
  omega
open MvPolynomial Koala73.Geometry Filter
variable{σ:Type} [Finite σ]{P:Ideal (MvPolynomial σ E)}{x:σ→E}
theorem curve_section(hp:P.IsPrime)(hx:x∈zeroLocus E P)(n m:ℕ):
  affineHilbertFunction P n+affineHilbertFunction P m≤affineHilbertFunction P (n+m)+1:=by
 let f:=Ideal.Quotient.liftₐ P (aeval x) (fun _ h=>hx _ h)
 have hu (q:ℕ):(1:MvPolynomial σ E ⧸ P)∈quotientDegreeLE P q:=
  mem_quotientDegreeLE.mpr ⟨1,by simp,map_one _⟩
 change finrank E (quotientDegreeLE P n)+finrank E (quotientDegreeLE P m) ≤
  finrank E (quotientDegreeLE P (n+m))+1
 apply point_product f (hu n) (hu m)
 intro a ha b hb
 obtain⟨a,ha',rfl⟩:=mem_quotientDegreeLE.mp ha
 obtain⟨b,hb',rfl⟩:=mem_quotientDegreeLE.mp hb
 rw[←map_mul]
 exact mk_mem_quotientDegreeLE ((totalDegree_mul ..).trans (Nat.add_le_add ha' hb'))
theorem curve_section_bound(hp:P.IsPrime)(hd:dim P=1)(hx:x∈zeroLocus E P)(n:ℕ):
  (affineHilbertFunction P n:ℚ)≤n*(affineHilbertPolynomial P).leadingCoeff+1:=by
 obtain⟨q,hq⟩:=eventually_atTop.mp (eventually_eval_affineHilbertPolynomial P)
 have h:(affineHilbertFunction P n:ℚ)+affineHilbertFunction P q ≤
   affineHilbertFunction P (n+q)+1:=by exact_mod_cast curve_section hp hx n q
 have hd':(affineHilbertPolynomial P).natDegree=1:=hd
 have he (m:ℕ) (hm:q≤ m):
   (affineHilbertFunction P m:ℚ) =
    (affineHilbertPolynomial P).leadingCoeff*m+(affineHilbertPolynomial P).coeff 0:=by
  rw[←hq m hm,Polynomial.leadingCoeff,hd']
  conv_lhs=>rhs;rw[Polynomial.eq_X_add_C_of_natDegree_le_one hd'.le]
  simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
 rw[he q le_rfl,he (n+q) (by omega),Nat.cast_add] at h
 linarith only[h]
end Aster71.Trace
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
open Module
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial (Fin 3) E)}
 {n m c:ℕ}{x:Fin 3→E}{R:MvPolynomial (Fin 3) E}
theorem shrink_section(h:I≤P)
  (hc:affineHilbertFunction P n<affineHilbertFunction I n):
  ∃g:MvPolynomial (Fin 3) E,g∈P∧g∉I∧g.totalDegree≤n:=by
 let f:=((Ideal.Quotient.factorₐ E h).toLinearMap.domRestrict
  (quotientDegreeLE I n)).codRestrict (quotientDegreeLE P n) (fun x=>by
   obtain⟨p,hp,hpx⟩:=mem_quotientDegreeLE.mp x.property
   rw[LinearMap.domRestrict_apply,←hpx]
   exact mk_mem_quotientDegreeLE hp)
 have hn:¬ Function.Injective f:=
  fun hi=>(not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
 rw[injective_iff_map_eq_zero] at hn
 push Not at hn
 obtain⟨⟨x,hx⟩,he,hn⟩:=hn
 obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hx
 refine⟨g,Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he),?_,hg⟩
 exact fun hm=>hn (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
theorem choose3(m:ℕ):
  (((m+3).choose 3:ℕ):ℚ)=((m:ℚ)+1)*(m+2)*(m+3)/6:=by
 have h:=congrArg (fun n:ℕ=>(n:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose (m+3) 3)
 norm_num[Nat.descFactorial,Nat.factorial] at h
 linarith only[h]
theorem section_full(_hr:R≠0)(hb:n<R.totalDegree):
  (n+3).choose 3≤affineHilbertFunction (Ideal.span {R}) n:=by
 have he:=affineHilbertFunction_bot (σ:=Fin 3) (k:=E) n
 rw[Nat.card_fin] at he
 rw[←he]
 by_contra! hc
 let f:=((Ideal.Quotient.factorₐ E (show ⊥ ≤ Ideal.span {R} from bot_le)).toLinearMap.domRestrict
  (quotientDegreeLE ⊥ n)).codRestrict (quotientDegreeLE (Ideal.span {R}) n) (fun x=>by
   obtain⟨p,hp,hpx⟩:=mem_quotientDegreeLE.mp x.property
   rw[LinearMap.domRestrict_apply,←hpx]
   exact mk_mem_quotientDegreeLE hp)
 have hn:¬ Function.Injective f:=
  fun hi=>(not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
 rw[injective_iff_map_eq_zero] at hn
 push Not at hn
 obtain⟨⟨x,hx⟩,he',hn⟩:=hn
 obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hx
 have hg₀:g≠0:=by rintro rfl;apply hn;exact Subtype.ext (map_zero _)
 have hgr:g∈Ideal.span {R}:=Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he')
 exact hb.not_ge ((totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp hgr) hg₀).trans hg)
theorem section_deep(hr:R≠0)(hc:(c:ℚ)≤R.totalDegree)(hc':c≤n/20):
  19*c*(n:ℚ)^2/40≤(affineHilbertFunction (Ideal.span {R}) n:ℚ):=by
 have h₁:(20:ℚ)*c≤n:=by exact_mod_cast (show 20*c≤n by omega)
 have h₀:=Nat.cast_nonneg (α:=ℚ) c
 by_cases hh:n<R.totalDegree
 · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
   rw[choose3]
   linarith only[mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n,pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
 rw[affineHilbertFunction_span_singleton hr (by omega:R.totalDegree≤n),
  Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega:R.totalDegree≤n)]
 have h₂:(R.totalDegree:ℚ)≤n:=by exact_mod_cast le_of_not_gt hh
 have he:((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
   ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3):=by
  gcongr<;>first | apply mul_nonneg<;>linarith | linarith
 have ha:0≤(n:ℚ)-20*c:=by linarith
 have hn:=Nat.cast_nonneg (α:=ℚ) n
 linarith only[he,mul_nonneg (mul_nonneg h₀ hn) ha,mul_nonneg h₀ ha,
  sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]
theorem section_min(hr:R≠0)(hc:(c:ℚ)≤R.totalDegree)(hc':c≤n/4):
  c*(n:ℚ)^2/3≤(affineHilbertFunction (Ideal.span {R}) n:ℚ):=by
 have h₁:(4:ℚ)*c≤n:=by exact_mod_cast (show 4*c≤n by omega)
 have h₀:=Nat.cast_nonneg (α:=ℚ) c
 by_cases hh:n<R.totalDegree
 · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
   rw[choose3]
   linarith only[mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n,pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
 rw[affineHilbertFunction_span_singleton hr (by omega:R.totalDegree≤n),
  Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega:R.totalDegree≤n)]
 have h₂:(R.totalDegree:ℚ)≤n:=by exact_mod_cast le_of_not_gt hh
 have he:((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
   ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3):=by
  gcongr<;>first | apply mul_nonneg<;>linarith | linarith
 have ha:0≤(n:ℚ)-4*c:=by linarith
 linarith only[he,mul_nonneg h₀ (sq_nonneg ((n:ℚ)-4*c)),
  mul_nonneg (sq_nonneg (c:ℚ)) ha,mul_nonneg h₀ ha,
  sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]
end Aster71.Trace
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem joint_degree(hd:dim I=2)(hr:Prime R)
  (hm:R∈I)(hf:H∉Ideal.span {R})(hg:H∈I):
  affineDegree I≤(R.totalDegree:ℚ)*H.totalDegree:=by
 have hi:=Ideal.isPrime_span_singleton_of_prime hr
 have hi':dim (Ideal.span {R})=3:=by
  have he:=natDegree_affineHilbertPolynomial_span_singleton_add_one hr.ne_zero hi.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at he
  exact Nat.succ.inj he
 have h₁:dim (Ideal.span {R}⊔Ideal.span {H})≤2:=
  (cut_drop hi hf).trans_eq (by rw[hi'])
 have h₂:Ideal.span {R}⊔Ideal.span {H}≤I:=
  sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
   ((Ideal.span_singleton_le_iff_mem _).mpr hg)
 have h₃:=(coeff_mono (B:=ordinary E Coord) h₂ h₁).trans
  (coeff_principal hi hi' hf (show(ordinary E Coord).lifts H H.totalDegree from ⟨H,le_rfl,rfl⟩))
 rw[←affineDegree_span_singleton hr.ne_zero,ordinary_coeff hi',ordinary_coeff hd]
 norm_num[Nat.factorial] at h₃ ⊢
 linarith only[h₃]
theorem window{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤1610000)(hm:a≤210*m)
  (hb:40000≤b)(hb':b≤8150*a):
  ∃n c k j:ℕ,2*n≤k*96∧k+j≤78750∧j≤31000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/20∧(n:ℚ)*b+1<19*c*(n:ℚ)^2/40):=by
 by_cases hhi:2000*a≤b
 · refine⟨3620000,min m 180000,75500,3000,by decide,by decide,by decide,
    min_le_left _ _,by omega,?_,?_⟩
   · push_cast;linarith
   right
   refine⟨by omega,?_⟩
   rcases le_total m 180000 with h|h
   · rw[min_eq_left h];push_cast;linarith
   rw[min_eq_right h];push_cast;linarith
 let t:=min 500000 ⌊7500*b/a⌋₊
 have ht:t≤500000:=min_le_left _ _
 have hta:(t:ℚ)*a≤7500*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:180≤(t:ℚ):=by
  have hh:(180:ℚ)≤7500*b/a:=(le_div_iff₀ ha).mpr (by linarith)
  exact_mod_cast (le_min (by decide:180≤500000) (Nat.le_floor hh))
 have hm':3*b+3<4*(t:ℚ)*m∧3*b+3<4*(t:ℚ)*t:=by
  have hx:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 500000 ⌊7500*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=500000:=by rw[show t=500000 from min_eq_left hh];norm_num
    rw[he] at hx ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (7500*b/a))
  rw[show ⌊7500*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 refine⟨4*t,min m t,47000,31000,by omega,by decide,by decide,min_le_left _ _,by omega,?_,?_⟩
 · push_cast;linarith
 left
 have hc:3*b+3<4*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 rw[Nat.cast_mul,Nat.cast_ofNat]
 linarith only[hlo,mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)]
theorem tangent_mid[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤210)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤1610000)
  (hz:40000≤affineDegree P)(hx:affineDegree P≤8150*affineDegree I)
  (hs:96≤ s)(hv:96≤v)(hf:78750≤r):Tangent D P:=by
 have he:=Projection.base_dim hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.prime_surface hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤210*p.totalDegree:=by
  apply(joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  window (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.excess
  exact load_unit h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=curve_section_bound h.prime h.dim_eq (h.sites z hz) n
 have hlarge:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (section_deep hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at hlarge
 norm_num[Nat.factorial] at hlarge
 rw[←hp'] at hlarge
 have hrank:=((Nat.cast_le.mpr (Projection.base_bound P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt hlarge
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=shrink_section hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have hcost:Tariff B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn.trans (Nat.mul_le_mul_left k hv)
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by omega)
  rw[h.speeds.second]
  have hcap:WeightCap (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   weight_ordinary (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact WeightCap.const _
  intro i
  change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact WeightCap.var _
 have hc':Still D P j₁ L:=h.still hcost (t:=1) (by decide) (by omega)
  (fun z hz=>thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
 apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end Aster71.Trace
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G A Z₀:MvPolynomial Coord E}{i a:Coord}
 {d:Derivation ℤ E E}{n k:ℕ}
theorem orbit_lower(hP:P.IsPrime)(hsep:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (h:active F 2)(hm:F∈P):dr d 1 (after 3) F∈P:=by
 have he:(scalarMotion d R).differential d F =
   pderiv 3 R*(Implicit.delta d (after 3) R 3 F):=by
  unfold scalarMotion Motion.differential Implicit.delta
  rw[dr_apply,dr_apply]
  simp only[Implicit.motion,mul_add,mul_sum,mul_assoc]
 have hu:=ht F hm
 rw[he,Implicit.delta_formula,h.silent (by decide:(2:Coord)<3),mul_zero,sub_zero] at hu
 exact(hP.mem_or_mem ((hP.mem_or_mem hu).resolve_left hsep)).resolve_left hsep
theorem advance{w:ℕ}(hP:P.IsPrime)(hsep:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (h:Law F i n w)(hm:F∈P)(hi:pderiv i F∉P)(hle:i≤2):
  ∃g u,g∈P∧Law g 2 n u∧u-2≤w-i.val∧pderiv 2 g∉P:=by
 generalize he:2-i.val=k
 induction k using Nat.strong_induction_on generalizing i F w with
 | ind k ih=>
  by_cases hi':i=2
  · subst i;exact⟨F,w,hm,h,by omega,hi⟩
  let a:Coord:=⟨i.val+1,by omega⟩
  have ha:i.val+1=a.val:=rfl
  have hh:=orbit_lower hP hsep ht (h.upper.weaken hle) hm
  have heq:dr d 1 (after 3) F=dr d 1 (after a) F:=by
   rw[dr_apply,dr_apply]
   congr 1
   refine sum_congr rfl fun m _=> ?_
   by_cases hm':m≤ i
   · simp only[after,dif_pos (show m<3 by omega),dif_pos (show m<a by omega)]
   rw[h.upper.silent (by omega:i< m),mul_zero,mul_zero]
  rw[heq] at hh
  obtain⟨g,u,hg,hl,he',hg'⟩:=ih (2-a.val) (by omega)
   (h.next (d:=d) (follows ha)) hh (by rwa[prolong_pd d h.upper ha]) (by omega) rfl
  exact⟨g,u,hg,hl,by omega,hg'⟩
theorem parameter[CharP E 2130706433](hp:P.IsPrime)(hs:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (hm:F∈P)(hne:F≠0)(hv:F.degreeOf 3=0)
  (hd:F.totalDegree<2130706433):
  ∃g∈P,active g 2∧pderiv 2 g∉P∧(pderiv 2 g).totalDegree≤F.totalDegree ∧
   weightedTotalDegree Fin.val (pderiv 2 g)≤weightedTotalDegree Fin.val F:=by
 have hn:=has_variable hp.ne_top hm hne
 let i:=F.vars.max' hn
 have hi:i∈F.vars:=max'_mem _ _
 have hl:i≤2:=by
  by_contra h
  exact mem_vars_iff_degreeOf_ne_zero.mp hi (by rw[show i=3 by omega,hv])
 have hq:Law F i F.totalDegree (weightedTotalDegree Fin.val F):=
  ⟨le_rfl,Finset.sup_le_iff.mp le_rfl,fun _ h=>le_max' _ _ h⟩
 obtain⟨f,k,b,hf,hk,hw,hfp,hk'⟩:=hq.descend hi hd hp.ne_top hm
 obtain⟨g,u,hg,hu,hl',hs'⟩:=advance hp hs ht hf hfp hk' (hk.trans hl)
 refine⟨g,hg,hu.upper,hs',(ordinary_partial ..).trans ((Nat.sub_le _ _).trans hu.ordinary),?_⟩
 exact(Finset.sup_le_iff.mpr (hu.index.pd 2)).trans (hl'.trans (hw.trans (Nat.sub_le _ _)))
theorem clear_top(ha:active A 2)(hz:active Z₀ 2)(G:MvPolynomial Coord E):
  ∃n q,active q 2∧ ∀P:Ideal (MvPolynomial Coord E),
   Z₀+MvPolynomial.X 3*A∈P→Ideal.Quotient.mk P q =
    Ideal.Quotient.mk P (G*A^n):=by
 induction G using MvPolynomial.induction_on with
 | C x=>exact⟨0,C x,by simp[active],fun _ _=>by simp⟩
 | add f g hf hg=>
  obtain⟨i,a,ha',he⟩:=hf
  obtain⟨j,b,hb',he'⟩:=hg
  refine⟨i+j,a*A^j+b*A^i,?_,fun P h=> ?_⟩
  · have hh:=kept_iff.mpr ha
    exact kept_iff.mp (by simpa using
     ((kept_iff.mpr ha').mul (hh.pow j)).add ((kept_iff.mpr hb').mul (hh.pow i)))
  rw[map_add,map_mul,map_mul _ b,he P h,he' P h]
  simp only[map_add,map_mul,map_pow,pow_add];ring
 | mul_X f i hf=>
  obtain⟨n,q,hq,he⟩:=hf
  by_cases hi:i=3
  · subst i
    refine⟨n+1,q*(-Z₀),kept_iff.mp ((kept_iff.mpr hq).mul (kept_iff.mpr hz).neg),fun P h=> ?_⟩
    have hh:=Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw[map_add,map_mul,add_comm,←eq_neg_iff_add_eq_zero] at hh
    rw[map_mul,he P h,map_neg,←hh]
    simp only[pow_succ,map_mul];ring
  have hu:active (MvPolynomial.X i:MvPolynomial Coord E) 2:=by
   intro j hj
   simp only[vars_X,mem_singleton] at hj
   omega
  refine⟨n,q*MvPolynomial.X i,kept_iff.mp ((kept_iff.mpr hq).mul (kept_iff.mpr hu)),fun P h=> ?_⟩
  rw[map_mul,he P h,←map_mul,mul_right_comm]
theorem transfer(hp:P.IsPrime)(hj:J.IsPrime)
  (hs:pderiv 3 R∉P)(hs':pderiv 3 R∉J)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (ht':Tangent ((scalarMotion d R).differential d) J)
  (he:Projection.base P=Projection.base J)(hf:F∈P)
  (hu:active F 2)(hv:pderiv 2 F∉P):J≤P:=by
 have iff₀ (G:MvPolynomial Coord E) (hg:active G 2):G∈P↔G∈J:=by
  conv_lhs=>rw[←Projection.back hg]
  change Projection.sectionAt 0 G∈Projection.base P↔_
  rw[he]
  change Projection.lower E (Projection.sectionAt 0 G)∈J↔_
  rw[Projection.back hg]
 have h:=orbit_lower hp hs ht hu hf
 have h':=orbit_lower hj hs' ht' hu ((iff₀ F hu).mp hf)
 rw[prolong d F (by rfl:(2:Coord).val+1=(3:Coord).val)] at h h'
 intro g hg
 obtain⟨n,q,hq,he⟩:=clear_top (active_pd (j:=2) hu) (active.shifted (d:=d) hu) g
 have hjq:q∈J:=Ideal.Quotient.eq_zero_iff_mem.mp ((he J h').trans
  (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hg)))
 have hpq:=(iff₀ q hq).mpr hjq
 have hh:=Ideal.Quotient.eq_zero_iff_mem.mp ((he P h).symm.trans
  (Ideal.Quotient.eq_zero_iff_mem.mpr hpq))
 exact(hp.mem_or_mem hh).resolve_right fun e=>hv (hp.mem_of_pow_mem _ e)
end Aster71.Trace
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open Polynomial
open scoped Classical
variable{E R:Type} [Field E][CommRing R][Nontrivial R][Algebra E R]{S:Subalgebra E R}
 {P:Ideal R}{x:R}{A B:Derivation ℤ R R}
private theorem drop_term{L:Type} [CommRing L][Nontrivial L]{p q:Polynomial L}{n:ℕ}
  (hn:0<n)(hp:p.natDegree≤n)(hq:q.natDegree≤n)
  (hc:p.coeff n=q.coeff n):(p-q).natDegree<n:=by
 suffices hh:(p-q).natDegree≤n-1 by omega
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[coeff_sub,sub_eq_zero]
 rcases eq_or_ne n i with rfl|h
 · exact hc
 rw[coeff_eq_zero_of_natDegree_lt (show p.natDegree< i by omega),
  coeff_eq_zero_of_natDegree_lt (show q.natDegree< i by omega)]
private theorem pseudo_drop{L:Type} [CommRing L][Nontrivial L]{p q:Polynomial L}
  (h:p.natDegree≤q.natDegree)(hn:0<q.natDegree):
  (C p.leadingCoeff*q-C q.leadingCoeff*(p*Polynomial.X^(q.natDegree-p.natDegree))).natDegree <
   q.natDegree:=by
 apply drop_term hn (natDegree_C_mul_le _ _)
  ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_))
 · rw[coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (by omega),
    Nat.sub_sub_self h,coeff_natDegree,coeff_natDegree,mul_comm]
 rw[natDegree_X_pow];omega
private theorem erase_drop{L:Type} [CommRing L][Nontrivial L]{p:Polynomial L}
  (hn:0<p.natDegree):(p-C p.leadingCoeff*Polynomial.X^p.natDegree).natDegree<p.natDegree:=by
 apply drop_term hn le_rfl ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le)
 rw[coeff_C_mul,coeff_X_pow_self,mul_one,coeff_natDegree]
theorem two_derivations(hp:P.IsPrime)
  (ha:∀y∈S,y∈P→ A y∈P)(hb:∀y∈S,y∈P→B y∈P)
  (p q:Polynomial S)(hf:aeval x p∈P)(hg:aeval x q∈P):
  A (aeval x p)*B (aeval x q)-A (aeval x q)*B (aeval x p)∈P:=by
 let e:Polynomial S →ₐ[S] R:=aeval x
 let φ:=Ideal.Quotient.mk P
 have he (p:Polynomial S):e (C p.leadingCoeff)∈S:=by
  rw[show e=aeval x from rfl,aeval_C];exact p.leadingCoeff.property
 let good (p q:Polynomial S):=φ (A (e p))*φ (B (e q))=φ (A (e q))*φ (B (e p))
 have hprod (D:Derivation ℤ R R) (v w:R) (hw:w∈P):
   φ (D (v*w))=φ v*φ (D w):=by
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
   show φ w=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hw,zero_mul,add_zero]
 have aux (n:ℕ) (u v:Polynomial S) (hu:e u∈P) (hv:e v∈P)
   (hn:u.natDegree+v.natDegree≤n):good u v:=by
  induction n using Nat.strong_induction_on generalizing u v with
  | ind n ih=>
   have step (f g:Polynomial S) (hf:e f∈P) (hg:e g∈P)
     (hl:f.natDegree+g.natDegree≤n)(hle:f.natDegree≤g.natDegree):
     good f g:=by
    by_cases hf₀:f.natDegree=0
    · have hfs:e f∈S:=by
       rw[eq_C_of_natDegree_eq_zero hf₀,show e=aeval x from rfl,aeval_C]
       exact(f.coeff 0).property
      unfold good
      rw[show φ (A (e f))=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (ha _ hfs hf),
        show φ (B (e f))=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hb _ hfs hf),
        zero_mul,mul_zero]
    let c:=C f.leadingCoeff
    by_cases hlead:e c∈P
    · let f':=f-c*Polynomial.X^f.natDegree
      have hdeg:f'.natDegree<f.natDegree:=erase_drop (by omega)
      have hf':e f'∈P:=by
       unfold f'
       rw[map_sub,map_mul]
       exact Ideal.sub_mem _ hf (Ideal.mul_mem_right _ _ hlead)
      have hh:=ih (f'.natDegree+g.natDegree) (by omega) f' g hf' hg le_rfl
      have heq (D:Derivation ℤ R R) (hD:D (e c)∈P):
        φ (D (e f'))=φ (D (e f)):=by
       unfold f'
       rw[map_sub,map_mul,map_sub,map_sub,mul_comm (e c),hprod _ _ _ hlead,
        show φ (D (e c))=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hD,mul_zero,sub_zero]
      unfold good at hh ⊢
      rwa[heq A (ha _ (he f) hlead),heq B (hb _ (he f) hlead)] at hh
    let b:=C g.leadingCoeff*Polynomial.X^(g.natDegree-f.natDegree)
    let g':=c*g-b*f
    have hdeg:g'.natDegree<g.natDegree:=by
     unfold g' b c
     rw[mul_assoc,mul_comm (Polynomial.X^_) f]
     exact pseudo_drop hle (by omega)
    have hg':e g'∈P:=by
     unfold g'
     rw[map_sub,map_mul,map_mul]
     exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hg) (Ideal.mul_mem_left _ _ hf)
    have hh:=ih (f.natDegree+g'.natDegree) (by omega) f g' hf hg' le_rfl
    have heq (D:Derivation ℤ R R):
      φ (D (e g'))=φ (e c)*φ (D (e g))-φ (e b)*φ (D (e f)):=by
     unfold g'
     rw[map_sub,map_mul,map_mul,map_sub,map_sub,hprod _ _ _ hg,hprod _ _ _ hf]
    unfold good at hh ⊢
    rw[heq A,heq B] at hh
    have hn:φ (e c)≠0:=fun h=>hlead (Ideal.Quotient.eq_zero_iff_mem.mp h)
    haveI:=hp
    apply mul_left_cancel₀ hn
    linear_combination hh
   rcases le_total u.natDegree v.natDegree with h|h
   · exact step u v hu hv hn h
   exact(step v u hv hu (by omega) h).symm
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 rw[map_sub,map_mul,map_mul,sub_eq_zero]
 exact aux _ p q hf hg le_rfl
end Aster71.Trace
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E} {s v l r:ℕ} {i:Coord} {w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord} {j:K→ Coord→E} {T:Finset K}
theorem present (h:G∈supported E (insert i w)):
  ∃p:Polynomial (supported E w),Polynomial.aeval (MvPolynomial.X i) p=G:=by
 rw[supported_eq_adjoin_X,Set.image_insert_eq] at h
 induction h using Algebra.adjoin_induction with
 | mem y hy=>
  rcases hy with rfl|hy
  · exact⟨Polynomial.X,Polynomial.aeval_X _⟩
  have hy':y∈supported E w:=Algebra.subset_adjoin hy
  exact⟨Polynomial.C ⟨y,hy'⟩,Polynomial.aeval_C ..⟩
 | algebraMap a=>
  exact⟨Polynomial.C ⟨_,(supported E w).algebraMap_mem a⟩,Polynomial.aeval_C ..⟩
 | add x y _ _ ha hb=>
  obtain⟨p,rfl⟩:=ha
  obtain⟨q,rfl⟩:=hb
  exact⟨p+q,map_add ..⟩
 | mul x y _ _ ha hb=>
  obtain⟨p,rfl⟩:=ha
  obtain⟨q,rfl⟩:=hb
  exact⟨p*q,map_mul ..⟩
theorem insert_variable (hp:P.IsPrime)
  (hw:∀g∈supported E w,g∈P→D g∈P)
  (hi:i∉w) (hf:F∈supported E (insert i w))
  (hfp:F∈P) (hfa:pderiv i F∉P) (hfd:D F∈P):
  ∀g∈supported E (insert i w),g∈P→D g∈P:=by
 intro g hg hgp
 let A:=Derivation.restrictScalars ℤ (pderiv i:Derivation E (MvPolynomial Coord E) _)
 have ha:∀y∈supported E w,y∈P→ A y∈P:=by
  intro y hy _
  change pderiv i y∈P
  rw[pderiv_eq_zero_of_notMem_vars (fun h=>hi (mem_supported.mp hy h))]
  exact Ideal.zero_mem _
 obtain⟨p,rfl⟩:=present hf
 obtain⟨q,rfl⟩:=present hg
 have hu:=two_derivations hp ha hw p q hfp hgp
 have hh:=Ideal.add_mem _ hu (Ideal.mul_mem_left _ (A (Polynomial.aeval (MvPolynomial.X i) q)) hfd)
 rw[sub_add_cancel] at hh
 exact(hp.mem_or_mem hh).resolve_left hfa
theorem base_vanish (hp:P.IsPrime) {x y:Coord→E} (hx:x∈zeroLocus E P)
  (hy:y∈zeroLocus E P) (hne:x 0≠y 0)
  (h:G∈supported E {0}) (hg:G∈P):G=0:=by
 have h₀:MvPolynomial.X 0-MvPolynomial.C (x 0)∉P:=by
  intro hm
  have hh:=hy _ hm
  rw[map_sub,aeval_X,aeval_C,sub_eq_zero] at hh
  exact hne hh.symm
 have he:∀i∈G.vars,i=0:=fun _ hi=>mem_supported.mp h hi
 rw[←diagonal_only he] at hg ⊢
 generalize diagonal G=p at hg ⊢
 induction p using WellFounded.induction (measure Polynomial.natDegree).wf with
 | h p ih=>
  by_cases hzero:p=0
  · rw[hzero,map_zero]
  have hval:=hx _ hg
  have hc:(aeval x).comp (Polynomial.aeval (R:=E) (MvPolynomial.X (σ:=Coord) (R:=E) 0)) =
    Polynomial.aeval (x 0):=by ext;simp
  have he':Polynomial.eval (x 0) p=0:=by
   rw[←Polynomial.coe_aeval_eq_eval,←hc];exact hval
  obtain⟨q,hq⟩:=Polynomial.dvd_iff_isRoot.mpr he'
  have hne':q≠0:=fun h=>hzero (by rw[hq,h,mul_zero])
  have hd:q.natDegree<p.natDegree:=by
   rw[hq,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hne',Polynomial.natDegree_X_sub_C];omega
  rw[hq,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C] at hg ⊢
  rw[ih q hd ((hp.mem_or_mem hg).resolve_left h₀),mul_zero]
end Aster71.Trace
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E} {s v l r:ℕ} {i:Coord} {w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord} {j:K→ Coord→E} {T:Finset K}
theorem on_pair (hp:P.IsPrime) (hd:dim P=1) {x:Coord→E} (hx:x∈zeroLocus E P)
  (hz:affineDegree P≤40000) (hi:i≠0):
  ∃G∈P,G∈supported E {i,0}∧G≠0∧G.totalDegree≤80000:=by
 let a:Fin 2→ Coord:= ![i,0]
 have hinj:Function.Injective a:=by
  intro u v he
  fin_cases u<;>fin_cases v
  · rfl
  · exact(hi he).elim
  · exact(hi he.symm).elim
  · rfl
 let L:=rename (R:=E) a
 let f:=Ideal.quotientMapₐ P L (bot_le:(⊥ : Ideal (MvPolynomial (Fin 2) E))≤P.comap L)
 let V:=quotientDegreeLE (⊥ : Ideal (MvPolynomial (Fin 2) E)) 80000
 let g:=f.toLinearMap.domRestrict V
 have hr:LinearMap.range g≤quotientDegreeLE P 80000:=by
  rintro _ ⟨⟨q,hq⟩,rfl⟩
  obtain⟨p,hp',rfl⟩:=mem_quotientDegreeLE.mp hq
  exact mk_mem_quotientDegreeLE ((totalDegree_rename_le a p).trans hp')
 have hn:¬ Function.Injective g:=by
  intro h'
  have hb:affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin 2) E)) 80000 ≤
    affineHilbertFunction P 80000:=
   LinearMap.finrank_le_finrank_of_injective
    (f:=g.codRestrict (quotientDegreeLE P 80000) (fun v=>hr ⟨v,rfl⟩))
    (fun _ _ hh=>h' (congrArg Subtype.val hh))
  have he:=curve_section_bound hp hd hx 80000
  rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from hd] at hz
  rw[affineHilbertFunction_bot,Nat.card_fin,Nat.choose_two_right] at hb
  have ht:(3200120001:ℚ)≤affineHilbertFunction P 80000:=by exact_mod_cast hb
  norm_num[Nat.factorial] at hz he
  linarith only[ht,he,hz]
 rw[injective_iff_map_eq_zero] at hn
 push Not at hn
 obtain⟨⟨q,hq⟩,he,hn⟩:=hn
 obtain⟨p,hp',rfl⟩:=mem_quotientDegreeLE.mp hq
 refine⟨L p,Ideal.Quotient.eq_zero_iff_mem.mp he,mem_supported.mpr ?_,?_,
  (totalDegree_rename_le a p).trans hp'⟩
 · intro z hz
   obtain⟨k,_,rfl⟩:=mem_image.mp (vars_rename a p hz)
   fin_cases k<;>simp[a]
 · intro hh
   have h₀:=(map_eq_zero_iff _ (rename_injective a hinj)).mp hh
   exact hn (Subtype.ext (show Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin 2) E)) p=0 by rw[h₀,map_zero]))
theorem pair_rel [CharP E 2130706433] (hp:P.IsPrime)
  {x y:Coord→E} (hx:x∈zeroLocus E P) (hy:y∈zeroLocus E P)
  (hne:x 0≠y 0) (h:G∈supported E {i,0}) (hg:G∈P)
  (h₀:G≠0) (hd:G.totalDegree≤80000):
  ∃F∈P,F∈supported E {i,0}∧F.totalDegree≤80000∧pderiv i F∉P:=by
 induction G using WellFounded.induction (measure totalDegree).wf with
 | h G ih=>
  by_cases hv:i∈G.vars
  · by_cases hl:pderiv i G∈P
    · have hne':=active_partial (show G.totalDegree<2130706433 by omega) hv
      have hl':pderiv i G∈supported E {i,0}:=
       mem_supported.mpr (fun _ hu=>mem_supported.mp h (partial_vars hu))
      have ht:0<G.totalDegree:=(Nat.pos_of_ne_zero
       (mem_vars_iff_degreeOf_ne_zero.mp hv)).trans_le (degreeOf_le_totalDegree ..)
      have he:=ordinary_partial G i
      exact ih _ (show(pderiv i G).totalDegree<G.totalDegree by omega)
       hl' hl hne' (by omega)
    exact⟨G,hg,h,hd,hl⟩
  apply(h₀ (base_vanish hp hx hy hne (mem_supported.mpr ?_) hg)).elim
  intro k hk
  rcases mem_supported.mp h hk with rfl|hh
  · exact(hv hk).elim
  exact hh
theorem tangent_small [CharP E 2130706433] (h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v) (hz:affineDegree P≤40000)
  (hs:96≤ s) (hv:96≤v) (hf:78750≤r) (hl:l≤r)
  (hj:Set.InjOn (fun z=>j z 0) (T:Set K)):Tangent D P:=by
 have hmany:1<T.card:=by
  by_contra! h'
  apply h.excess
  have he:1≤(r:ℚ)/l:=by
   rw[le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
   exact_mod_cast hl
  exact load_unit h.dim_eq ((show(T.card:ℚ)≤1 by exact_mod_cast h').trans he)
 obtain⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp hmany
 have hm:j x 0≠j y 0:=fun he=>hne (hj hx hy he)
 have hu:∀w:Finset Coord, ∀g∈supported E (insert 0 (w:Set Coord)),g∈P→D g∈P:=by
  intro w
  induction w using Finset.induction_on with
  | empty=>
   intro g hg hgp
   rw[Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord)={0} by ext;simp] at hg
   rw[base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
   exact Ideal.zero_mem _
  | @insert i w hi ih=>
   rw[coe_insert,Set.insert_comm]
   by_cases hed:i=0
   · subst i
     simpa using ih
   let u:=insert (0:Coord) (w:Set Coord)
   have hw₀:(0:Coord)∈u:=Set.mem_insert _ _
   have hi':i∉u:=by simp[u,hi,hed]
   obtain⟨g,hg,hwg,hg₀,hdg⟩:=on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
   obtain⟨f,hf',hfw,hfd,hfp⟩:=
    pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
   have hd:=h.impose hc hf' (k:=2500) (n:=2) (by omega) (by omega) (by omega)
   have hh:f∈supported E (insert i u):=
    supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
   exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
 intro g hg
 exact hu univ g (mem_supported.mpr (by simp)) hg
end Aster71.Trace
end
end
section
-- SweepWindow
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem sweep_joint_degree(hd:dim I=2)(hr:Prime R)
  (hm:R∈I)(hf:H∉Ideal.span {R})(hg:H∈I):
  affineDegree I≤(R.totalDegree:ℚ)*H.totalDegree:=by
 have hi:=Ideal.isPrime_span_singleton_of_prime hr
 have hi':dim (Ideal.span {R})=3:=by
  have he:=natDegree_affineHilbertPolynomial_span_singleton_add_one hr.ne_zero hi.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at he
  exact Nat.succ.inj he
 have h₁:dim (Ideal.span {R}⊔Ideal.span {H})≤2:=
  (cut_drop hi hf).trans_eq (by rw[hi'])
 have h₂:Ideal.span {R}⊔Ideal.span {H}≤I:=
  sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
   ((Ideal.span_singleton_le_iff_mem _).mpr hg)
 have h₃:=(coeff_mono (B:=ordinary E Coord) h₂ h₁).trans
  (coeff_principal hi hi' hf (show(ordinary E Coord).lifts H H.totalDegree from ⟨H,le_rfl,rfl⟩))
 rw[←affineDegree_span_singleton hr.ne_zero,ordinary_coeff hi',ordinary_coeff hd]
 norm_num[Nat.factorial] at h₃ ⊢
 linarith only[h₃]
theorem section_tight{R:MvPolynomial (Fin 3) E}{n c:ℕ}(hr:R≠0)(hc:(c:ℚ)≤R.totalDegree)(hc':c≤n/100):
  99*c*(n:ℚ)^2/200≤(affineHilbertFunction (Ideal.span {R}) n:ℚ):=by
 have h₁:(100:ℚ)*c≤n:=by exact_mod_cast (show 100*c≤n by omega)
 have h₀:=Nat.cast_nonneg (α:=ℚ) c
 by_cases hh:n<R.totalDegree
 · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
   rw[choose3]
   linarith only[mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n,pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
 rw[affineHilbertFunction_span_singleton hr (by omega:R.totalDegree≤n),
  Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega:R.totalDegree≤n)]
 have h₂:(R.totalDegree:ℚ)≤n:=by exact_mod_cast le_of_not_gt hh
 have he:((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
   ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3):=by
  gcongr<;>first | apply mul_nonneg<;>linarith | linarith
 have ha:0≤(n:ℚ)-100*c:=by linarith
 have hn:=Nat.cast_nonneg (α:=ℚ) n
 linarith only[he,mul_nonneg (mul_nonneg h₀ hn) ha,mul_nonneg h₀ ha,
  sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]
def SpanFits(v r:ℕ)(a b:ℚ):Prop:=
  (181≤v∧77250≤r∧b≤13180*a) ∨
  (175≤v∧77330≤r∧b≤12780*a) ∨
  (165≤v∧77540≤r∧b≤11720*a) ∨
  (97≤v∧79570≤r∧b≤6870*a) ∨
  (55≤v∧77750≤r∧b≤3940*a) ∨
  (25≤v∧90320≤r∧b≤2100*a)
theorem sweep_window{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤1982000)(hm:a≤247*m)
  (hb:40000≤b)(hx:SpanFits v r a b):
  ∃n c k j:ℕ,2*n≤k*v∧k+j≤r∧j≤37000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 have hmin:77250≤r:=by rcases hx with h|h|h|h|h|h<;>omega
 by_cases hhi:800*a≤b
 · rcases hx with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
   · by_cases hmid:9700*a≤b
     · refine⟨6908000,min m 69080,76340,720,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
       · push_cast;linarith
       right
       refine⟨by omega,?_⟩
       rcases le_total m 69080 with h|h
       · rw[min_eq_left h];push_cast;linarith
       rw[min_eq_right h];push_cast;linarith
     refine⟨5100000,min m 51000,58500,6400,by omega,by omega,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 51000 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   · by_cases hmid:9700*a≤b
     · refine⟨6690000,min m 66900,76470,700,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
       · push_cast;linarith
       right
       refine⟨by omega,?_⟩
       rcases le_total m 66900 with h|h
       · rw[min_eq_left h];push_cast;linarith
       rw[min_eq_right h];push_cast;linarith
     refine⟨5100000,min m 51000,58500,6400,by omega,by omega,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 51000 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   · by_cases hmid:2300*a≤b
     · refine⟨6140000,min m 61400,74500,2700,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
       · push_cast;linarith
       right
       refine⟨by omega,?_⟩
       rcases le_total m 61400 with h|h
       · rw[min_eq_left h];push_cast;linarith
       rw[min_eq_right h];push_cast;linarith
     refine⟨1440000,min m 14400,17500,1801,by omega,by omega,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 14400 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   · refine⟨3600000,min m 36000,74230,4501,by omega,by omega,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 36000 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   · refine⟨2065000,min m 20650,75100,2585,by omega,by omega,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 20650 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
   · refine⟨1100000,min m 11000,88000,1380,by omega,by omega,by decide,
      min_le_left _ _,by omega,?_,?_⟩
     · push_cast;linarith
     right
     refine⟨by omega,?_⟩
     rcases le_total m 11000 with h|h
     · rw[min_eq_left h];push_cast;linarith
     rw[min_eq_right h];push_cast;linarith
 let t:=min 160000 ⌊9000*b/a⌋₊
 have ht:t≤160000:=min_le_left _ _
 have hta:(t:ℚ)*a≤9000*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:181≤(t:ℚ):=by
  have hh:(181:ℚ)≤9000*b/a:=(le_div_iff₀ ha).mpr (by linarith)
  exact_mod_cast (le_min (by decide:181≤160000) (Nat.le_floor hh))
 have hm':3*b+3<4*(t:ℚ)*m∧3*b+3<4*(t:ℚ)*t:=by
  have hx:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 160000 ⌊9000*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=160000:=by rw[show t=160000 from min_eq_left hh];norm_num
    rw[he] at hx ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (9000*b/a))
  rw[show ⌊9000*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 refine⟨4*t,min m t,r-37000,37000,?_,by omega,by decide,min_le_left _ _,by omega,?_,?_⟩
 · rcases hx with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩
   · exact le_trans (by omega:2*(4*t)≤39990*181) (Nat.mul_le_mul (by omega) h₁)
   · exact le_trans (by omega:2*(4*t)≤40060*175) (Nat.mul_le_mul (by omega) h₁)
   · exact le_trans (by omega:2*(4*t)≤40360*165) (Nat.mul_le_mul (by omega) h₁)
   · exact le_trans (by omega:2*(4*t)≤42400*97) (Nat.mul_le_mul (by omega) h₁)
   · exact le_trans (by omega:2*(4*t)≤40750*55) (Nat.mul_le_mul (by omega) h₁)
   exact le_trans (by omega:2*(4*t)≤52800*25) (Nat.mul_le_mul (by omega) h₁)
 · push_cast;linarith
 left
 have hc:3*b+3<4*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 rw[Nat.cast_mul,Nat.cast_ofNat]
 linarith only[hlo,mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)]
theorem tangent_wide[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤247)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤1982000)
  (hz:40000≤affineDegree P)(hx:SpanFits v r (affineDegree I) (affineDegree P))
  (hs:v≤ s):Tangent D P:=by
 have he:=Projection.base_dim hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.prime_surface hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤247*p.totalDegree:=by
  apply(sweep_joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  sweep_window (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.excess
  exact load_unit h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=curve_section_bound h.prime h.dim_eq (h.sites z hz) n
 have hlarge:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (section_tight hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at hlarge
 norm_num[Nat.factorial] at hlarge
 rw[←hp'] at hlarge
 have hrank:=((Nat.cast_le.mpr (Projection.base_bound P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt hlarge
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=shrink_section hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have hcost:Tariff B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by omega)
  rw[h.speeds.second]
  have hcap:WeightCap (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   weight_ordinary (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact WeightCap.const _
  intro i
  change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact WeightCap.var _
 have hc':Still D P j₁ L:=h.still hcost (t:=1) (by decide) (by omega)
  (fun z hz=>thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
 apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end Aster71.Trace
end
end
section
-- SweepSmall
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E} {s v l r:ℕ} {i:Coord} {w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord} {j:K→ Coord→E} {T:Finset K}
theorem tangent_lower [CharP E 2130706433] (h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v) (hz:affineDegree P≤40000)
  (hs:25≤ s) (hv:25≤v) (hf:77250≤r) (hl:l≤r)
  (hj:Set.InjOn (fun z=>j z 0) (T:Set K)):Tangent D P:=by
 have hmany:1<T.card:=by
  by_contra! h'
  apply h.excess
  have he:1≤(r:ℚ)/l:=by
   rw[le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
   exact_mod_cast hl
  exact load_unit h.dim_eq ((show(T.card:ℚ)≤1 by exact_mod_cast h').trans he)
 obtain⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp hmany
 have hm:j x 0≠j y 0:=fun he=>hne (hj hx hy he)
 have hu:∀w:Finset Coord, ∀g∈supported E (insert 0 (w:Set Coord)),g∈P→D g∈P:=by
  intro w
  induction w using Finset.induction_on with
  | empty=>
   intro g hg hgp
   rw[Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord)={0} by ext;simp] at hg
   rw[base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
   exact Ideal.zero_mem _
  | @insert i w hi ih=>
   rw[coe_insert,Set.insert_comm]
   by_cases hed:i=0
   · subst i
     simpa using ih
   let u:=insert (0:Coord) (w:Set Coord)
   have hw₀:(0:Coord)∈u:=Set.mem_insert _ _
   have hi':i∉u:=by simp[u,hi,hed]
   obtain⟨g,hg,hwg,hg₀,hdg⟩:=on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
   obtain⟨f,hf',hfw,hfd,hfp⟩:=
    pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
   have hd:=h.impose hc hf' (k:=9600) (n:=2) (by omega) (by omega) (by omega)
   have hh:f∈supported E (insert i u):=
    supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
   exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
 intro g hg
 exact hu univ g (mem_supported.mpr (by simp)) hg
end Aster71.Trace
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
-- Last-coordinate chart and elimination identity adapted from Atlas71.Last.
noncomputable section
namespace Aster71.Shadow
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n i:ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable{P:Ideal (MvPolynomial (Fin (n+1)) k)}{F:MvPolynomial (Fin (n+1)) k}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
def roll(k:Type)[Field k](n:ℕ):
  MvPolynomial (Fin (n+1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k):=
 (renameEquiv k (finRotate (n+1))).trans (finSuccEquiv k n)
theorem roll_eq(f:A):roll k n f=finSuccEquiv k n (rename (finRotate (n+1)) f):=rfl
theorem shift_rotate(i:Fin n):finRotate (n+1) i.castSucc=i.succ:=finRotate_of_lt i.isLt
theorem roll_degree(f:A):(roll k n f).natDegree=degreeOf (Fin.last n) f:=by
 rw[roll_eq,natDegree_finSuccEquiv,←finRotate_last,degreeOf_rename_of_injective
  (finRotate (n+1)).injective]
theorem roll_rename(f:B):roll k n (rename Fin.castSucc f)=Polynomial.C f:=by
 let h:B →ₐ[k] Polynomial B:=(roll k n).toAlgHom.comp (rename Fin.castSucc)
 let h':B →ₐ[k] Polynomial B:=Polynomial.CAlgHom
 have he:h=h':=by
  ext i:1
  change roll k n (rename Fin.castSucc (MvPolynomial.X i))=Polynomial.C (MvPolynomial.X i)
  rw[roll_eq,rename_X,rename_X,shift_rotate,finSuccEquiv_X_succ]
 exact AlgHom.congr_fun he f
theorem roll_support{d:Fin n →₀ ℕ}
  (h:d∈((roll k n F).coeff i).support):
  ∃m∈F.support, ∀j:Fin n,d j=m j.castSucc:=by
 rw[roll_eq,mem_support_coeff_finSuccEquiv,support_rename_of_injective
  (finRotate (n+1)).injective] at h
 obtain⟨m,hm,he⟩:=mem_image.mp h
 refine⟨m,hm,fun j=> ?_⟩
 have hv:=Finsupp.mapDomain_apply_of_injective (finRotate (n+1)).injective m j.castSucc
 rw[he,shift_rotate,Finsupp.cons_succ] at hv
 exact hv
theorem eliminate(hf:F∈P)(hg:0<degreeOf (Fin.last n) F){G:A}(h:G∈P):
  (roll k n F).resultant (roll k n G) (roll k n F).natDegree (roll k n G).natDegree ∈
   P.comap (rename Fin.castSucc:B →ₐ[k] A):=by
 have hn:(roll k n F).natDegree≠0:=by rw[roll_degree];exact hg.ne'
 obtain⟨p,q,_,_,he⟩:=Polynomial.exists_mul_add_mul_eq_C_resultant (roll k n F) (roll k n G)
  le_rfl le_rfl (.inl hn)
 rw[←roll_rename] at he
 have he':=congrArg (roll k n).symm he
 rw[map_add,map_mul,map_mul,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,
  AlgEquiv.symm_apply_apply] at he'
 rw[Ideal.mem_comap,←he']
 exact P.add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_right _ _ h)
open Koala73.Geometry
theorem exact_elim(hf:Prime F)(hg:0<degreeOf (Fin.last n) F){G:A}
  (hh:G∉Ideal.span {F}):
  (roll k n F).resultant (roll k n G)≠0:=by
 let ρ:=algebraMap B (FractionRing B)
 have inj:Function.Injective ρ:=IsFractionRing.injective _ _
 have hr:Irreducible (roll k n F):=(MulEquiv.irreducible_iff (roll k n).toMulEquiv).mpr hf.irreducible
 have hm:=hr.isPrimitive (by rw[roll_degree];exact hg.ne')
 have h₁:Irreducible (Polynomial.map ρ (roll k n F)):=
  hm.irreducible_iff_irreducible_map_fraction_map.mp hr
 have h₂:IsCoprime (Polynomial.map ρ (roll k n F)) (Polynomial.map ρ (roll k n G)):=by
  apply h₁.coprime_iff_not_dvd.mpr
  intro h
  have hv:=hm.dvd_of_fraction_map_dvd_fraction_map h
  apply hh
  rw[Ideal.mem_span_singleton]
  simpa using map_dvd (roll k n).symm hv
 have he:=Polynomial.resultant_ne_zero _ _ h₂
 rw[Polynomial.natDegree_map_eq_of_injective inj,Polynomial.natDegree_map_eq_of_injective inj,
  Polynomial.resultant_map_map] at he
 exact fun h=>he (by rw[h,map_zero])
theorem price{a b:ℕ}{w:Fin n→ℕ}{p q:Polynomial B}
  (hp:∀i,WeightCap w a (p.coeff i))(hq:∀i,WeightCap w b (q.coeff i)):
  WeightCap w (p.natDegree*b+q.natDegree*a) (p.resultant q):=by
 let d:=p.natDegree
 let e:=q.natDegree
 let t:Fin (d+e)→ℕ:=Fin.addCases (fun _:Fin d=>b) (fun _:Fin e=>a)
 have hb:p.natDegree*b+q.natDegree*a= ∑j,t j:=by
  rw[Fin.sum_univ_add t]
  simp[t,d,e]
 rw[hb,Polynomial.resultant,Matrix.det_apply]
 apply WeightCap.sum
 intro σ _
 have hu:WeightCap w (∑j,t j) (∏j,p.sylvester q d e (σ j) j):=by
  apply WeightCap.prod (g:=t)
  intro j _
  induction j using Fin.addCases with
  | left l=>
   simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,t]
   split
   · exact hq _
   exact WeightCap.zero
  | right l=>
   simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,t]
   split
   · exact hp _
   exact WeightCap.zero
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh|hh
 · simpa[hh] using hu
 simpa[hh] using hu.neg
theorem roll_cap{a:ℕ}{w:Fin (n+1)→ℕ}(h:WeightCap w a F)(j:ℕ):
  WeightCap (fun m:Fin n=>w m.castSucc) a ((roll k n F).coeff j):=by
 intro d hd
 obtain⟨m,hm,he⟩:=roll_support hd
 refine le_trans ?_ (h m hm)
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,Fin.sum_univ_castSucc]
 simp only[he]
 exact Nat.le_add_right ..
theorem order_cap{a:ℕ}{w:Fin (n+1)→ℕ}(h:WeightCap w a F):
  (roll k n F).natDegree*w (Fin.last n)≤a:=by
 rw[roll_degree]
 by_cases ht:w (Fin.last n)=0
 · simp[ht]
 rw[←Nat.le_div_iff_mul_le (by omega)]
 apply degreeOf_le_iff.mpr
 intro m hm
 rw[Nat.le_div_iff_mul_le (by omega)]
 refine le_trans ?_ (h m hm)
 rw[Finsupp.weight_eq_sum,Fin.sum_univ_castSucc]
 exact Nat.le_add_left ..
end Aster71.Shadow
end
end
section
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
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{s v b w l:ℕ}
theorem plane_eq{I:Ideal (MvPolynomial (Fin 3) E)}{H:MvPolynomial (Fin 3) E}
  (hd:dim I=2)(h:Prime H)(hm:H∈I):Ideal.span {H}=I:=by
 have hi:=Ideal.isPrime_span_singleton_of_prime h
 have hdim:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.ne_zero hi.ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hdim
 have he:dim (Ideal.span {H})=2:=Nat.succ.inj hdim
 have hl:=(Ideal.span_singleton_le_iff_mem I).mpr hm
 refine le_antisymm hl ?_
 intro g hg
 by_contra hn
 have hu:=sup_le hl ((Ideal.span_singleton_le_iff_mem _).mpr hg)
 have hx:=(natDegree_affineHilbertPolynomial_le_of_le hu).trans (cut_drop hi hn)
 change dim I≤dim (Ideal.span {H})-1 at hx
 omega
theorem remove{I:Ideal (MvPolynomial (Fin 3) E)}(hi:I.IsPrime)(hd:dim I=2)
  {H:MvPolynomial (Fin 3) E}(hn:H≠0):
  ∃L,L∣H∧L∉I∧ ∀J:Ideal (MvPolynomial (Fin 3) E),J.IsPrime→dim J=2 →
   H∈J→ L∉J→I=J:=by
 induction H using WellFounded.induction (measure totalDegree).wf with
 | h H ih=>
  by_cases hh:H∈I
  · obtain⟨f,hf,hp,g,rfl⟩:=prime_at hi hh hn
    have hne:=right_ne_zero_of_mul hn
    have hpos:0<f.totalDegree:=by
     by_contra! he
     have hu:f.vars= ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact mem_vars_iff_degreeOf_ne_zero.mp hi
       (Nat.eq_zero_of_le_zero ((degreeOf_le_totalDegree ..).trans he))
     have he':=vars_eq_empty_iff_eq_C.mp hu
     have hne:f.coeff 0≠0:=fun h=>hp.ne_zero (he'.trans (by rw[h,map_zero]))
     apply hp.not_isUnit
     rw[he']
     exact(isUnit_iff_ne_zero.mpr hne).map _
    have hlt:g.totalDegree<(f*g).totalDegree:=by
     rw[totalDegree_mul_of_isDomain hp.ne_zero hne];omega
    obtain⟨L,hL,hL',he⟩:=ih g hlt hne
    refine⟨L,dvd_mul_of_dvd_right hL _,hL',fun J hj hd' hfg hLJ=> ?_⟩
    rcases hj.mem_or_mem hfg with h|h
    · exact(plane_eq hd hp hf).symm.trans (plane_eq hd' hp h)
    exact he _ hj hd' h hLJ
  exact⟨H,dvd_refl _,hh,fun _ _ _ h h'=>(h' h).elim⟩
theorem charge{w:Coord→ℕ}{a b k:ℕ}(hQ:WeightCap w a Q)(hF:WeightCap w b F)
  (hne:(roll E 3 Q).resultant (roll E 3 F)≠0)
  {L:MvPolynomial (Fin 3) E}(hl:L∣(roll E 3 Q).resultant (roll E 3 F))
  (ht:(roll E 3 Q).natDegree*b+(roll E 3 F).natDegree*a≤k):
  WeightCap w k (Projection.lower E L):=by
 have hc:=price (roll_cap hQ) (roll_cap hF)
 let u:=fun i:Fin 3=>w i.castSucc
 have hu:weightedTotalDegree u ((roll E 3 Q).resultant (roll E 3 F))≤k:=
  Finset.sup_le_iff.mpr (hc.mono ht)
 have h₁:WeightCap u k L:=Finset.sup_le_iff.mp
  ((weightedTotalDegree_le_of_dvd u hl hne).trans hu)
 refine h₁.substitute (Projection.lower E).toRingHom ?_ ?_
 · intro c
   change WeightCap w 0 (rename Fin.castSucc (C (σ:=Fin 3) c))
   rw[rename_C];exact WeightCap.const _
 intro i
 change WeightCap w (w i.castSucc) (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
 rw[rename_X];exact WeightCap.var _
theorem separate[Infinite E][CharP E 2130706433]
  (hp:P.IsPrime)(hd:dim P=2)(hm:R∈P)(hr:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (he:Speeds B l s v)(hs:96≤ s)(hmax:s≤420)(hv:96≤v)
  (hq:Prime Q)(ha:3∈Q.vars)(hl:Law Q 3 b w)
  (hb:2*(b-1)≤ s)(hb':b≤210)(hw:w≤90)(hws:33*v≤20*s+19)(hwv:2*(w-3)+1≤v)
  (hF:F∉Ideal.span {Q})(hF':F.totalDegree≤7652)(hfw:WeightCap Fin.val 3284 F)
  (hqp:Q∈P)(hfp:F∈P):
  ∃L∉P,Tariff B s v L 1380 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((scalarMotion d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=exact_elim hq hu hF
 have pd:=Projection.base_dim hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':WeightCap Fin.val w Q:=hl.index
 have h₁:=order_cap hq'
 have h₂:=order_cap hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤3284 at h₂
 have hfull:Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 1380:=by
  refine⟨?_,?_⟩
  · rw[he.first]
    apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
    have:=Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤1094 by omega)
    omega
  · rw[he.second]
    apply charge hq' hfw hn (dvd_refl _)
    have:=Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤1094 by omega)
    omega
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=eliminate hqp hu hfp
 obtain⟨a,heq⟩:=hL
 rw[heq] at hm' hn
 rw[heq,map_mul] at hfull
 have ha':Projection.lower E a∈P:=(pp.mem_or_mem hm').resolve_left hL'
 have hne:Projection.lower E a≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
   (right_ne_zero_of_mul hn)
 have hne':Projection.lower E L≠0:=fun h=>hL' (show Projection.lower E L∈P by
  rw[h];exact Ideal.zero_mem _)
 have H:=hfull.first
 have K:=hfull.second
 rw[he.first] at H
 rw[he.second] at K
 have hd':=total_of_cap H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤1380*v:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
  (by omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{s v b w l:ℕ}
variable{A:Ideal (MvPolynomial Coord E)}{x:Coord→E}
theorem linear_below(j:Coord)(h:∀i,i≤2→i≠j→ offset x i∈A)
  (h₂:(thick x 1)^2≤A)(p:MvPolynomial (Fin 3) E):
  Projection.lower E p-C (eval x (Projection.lower E p))-
   C (eval x (pderiv j (Projection.lower E p)))*offset x j∈A:=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp[Projection.lower]
 | add p q hp hq=>
  rw[map_add,map_add,map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm,
   add_sub_add_comm]
  exact Ideal.add_mem _ hp hq
 | mul_X p i hp=>
  rw[map_mul,show Projection.lower E (MvPolynomial.X i)=MvPolynomial.X i.castSucc by
   simp[Projection.lower]]
  generalize Projection.lower E p=r at hp ⊢
  have hle:i.castSucc≤(2:Coord):=by fin_cases i<;>decide
  generalize i.castSucc=k at hle ⊢
  have hx:offset x j*offset x k∈A:=by
   apply h₂
   rw[sq]
   exact Ideal.mul_mem_mul (offset_mem _ _) (offset_mem _ _)
  have h':(r-C (eval x r))*MvPolynomial.X k -
    C (eval x (pderiv j r))*C (x k)*offset x j∈A:=by
   have hh:=Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X k) _ hp)
    (Ideal.mul_mem_left _ (C (eval x (pderiv j r))) hx)
   convert hh using 1
   unfold offset
   ring
  rw[map_mul,eval_X,map_mul,pderiv_mul]
  by_cases hi:k=j
  · subst k
    simpa only[pderiv_X_self,mul_one,map_add,map_mul,eval_X,
     add_mul,sub_mul] using (show
     r*MvPolynomial.X j-C (eval x r)*C (x j)-
      (C (eval x (pderiv j r))*C (x j)+C (eval x r))*offset x j∈A by
      convert h' using 1;unfold offset;ring)
  · rw[pderiv_X_of_ne hi,mul_zero,add_zero,map_mul,eval_X,map_mul]
    convert Ideal.add_mem _ h' (Ideal.mul_mem_left _ (C (eval x r)) (h k hle hi)) using 1
    unfold offset
    ring
theorem regular_pair(hx:x∈zeroLocus E P)
  (hR:R∈P)(hr:eval x (pderiv 3 R)≠0)
  (hf:F∈P)(ha:active F 2)(hs:eval x (pderiv 2 F)≠0)
  (hp:P≤A)(h₂:(thick x 1)^2≤A)
  (ho:∀i:Fin 2,offset x i.castSucc.castSucc∈A):thick x 1≤A:=by
 have hv:eval x F=0:=by rw[←aeval_eq_eval];exact hx F hf
 have he (i:Coord) (hi:i≤2) (hn:i≠2):offset x i∈A:=ho ⟨i.val,by omega⟩
 apply regular_point hx hR hr hp h₂
 intro i
 by_cases hi:i.castSucc=2
 · rw[hi]
   have hl:=linear_below 2 he h₂ (Projection.sectionAt 0 F)
   rw[Projection.back ha,hv,map_zero,sub_zero] at hl
   have hh:=Ideal.sub_mem _ (hp hf) hl
   rw[sub_sub_cancel] at hh
   have hd:=Ideal.mul_mem_left _ (C ((eval x (pderiv 2 F))⁻¹)) hh
   rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hd
 exact he i.castSucc (by fin_cases i<;>decide) hi
def lowShift(x:Fin 4→E):MvPolynomial (Fin 2) E →ₐ[E] MvPolynomial (Fin 4) E:=
 aeval (fun i:Fin 2=>offset x i.castSucc.castSucc)
theorem lowShift_X(x:Fin 4→E)(i:Fin 2):
  lowShift x (MvPolynomial.X i)= offset x i.castSucc.castSucc:=by simp[lowShift]
theorem low_nonzero(_hp:P.IsPrime)(hd:dim P=1)(hx:x∈zeroLocus E P):
  ∃p:MvPolynomial (Fin 2) E,p≠0∧p.coeff 0=0∧lowShift x p∈P:=by
 have he:dim (P.comap (lowShift x))≤dim P:=
  natDegree_affineHilbertPolynomial_le_of_injective (Ideal.quotientMapₐ P (lowShift x) le_rfl)
   Ideal.quotientMap_injective
 have hn:¬ P.comap (lowShift x)≤ ⊥ := by
  intro h
  rw[bot_unique h,dim,natDegree_affineHilbertPolynomial_bot] at he
  simp[hd] at he
 have hb:∃p:MvPolynomial (Fin 2) E,p≠0∧lowShift x p∈P:=by
  by_contra! h
  apply hn
  intro p hm
  rw[Ideal.mem_bot]
  exact by_contra fun hn'=>h p hn' hm
 obtain⟨p,hp',hm⟩:=hb
 refine⟨p,hp',?_,hm⟩
 have hh:(aeval x).comp (lowShift x)=aeval (0:Fin 2→E):=by
  ext i
  simp[lowShift,offset]
 rw[←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←hh]
 exact hx _ hm
theorem regular_curve[Infinite E](hp:P.IsPrime)(hd:dim P=1)
  (hx:x∈zeroLocus E P)(hH:R∈P)
  (hs:eval x (pderiv 3 R)≠0)
  (hf:F∈P)(ha:active F 2)(ht:eval x (pderiv 2 F)≠0):∃e,ReducedBy P x 1 e:=by
 obtain⟨p,hp',h0,hm⟩:=low_nonzero hp hd hx
 obtain⟨e,v,hv,hv',hl,hr⟩:=Aster71.initial_form hp' h0 1
 let D:=thick x 1
 let z:=offset x 1*C ((v 1)⁻¹)
 have hz:z∈D:=Ideal.mul_mem_right _ _ (offset_mem _ _)
 let w (i:Fin 2):=offset x i.castSucc.castSucc-z*C (v i)
 let L:=[w 0]
 let B:=cutList L
 have hw (i:Fin 2):w i∈B:=by
  fin_cases i
  · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · have hh:w 1=0:=by
     change offset x 1-offset x 1*C ((v 1)⁻¹)*C (v 1)=0
     rw[mul_assoc,←map_mul,inv_mul_cancel₀ hv,map_one,mul_one,sub_self]
    change w 1∈B
    rw[hh];exact Ideal.zero_mem _
 have hd' (i:Fin 2):w i∈D:=Ideal.sub_mem _ (offset_mem _ _)
  (Ideal.mul_mem_right _ _ hz)
 refine⟨e,L,rfl,?_,?_⟩
 · simp only[L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
   exact⟨hd' _,bot_le⟩
 refine Aster71.remove_direction hz ?_ (Aster71.direction_force (fun i=>by
  rw[lowShift_X];exact offset_mem _ _) hm hz (fun i=>by
  rw[lowShift_X];exact hw i) hv' hl hr)
 apply regular_pair hx hH hs hf ha ht (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right
 intro i
 have hu:offset x i.castSucc.castSucc∈B⊔Ideal.span {z}:=by
  exact Submodule.mem_sup.mpr ⟨_,hw i,_,
   Ideal.mul_mem_right (C (v i)) _ (Ideal.mem_span_singleton_self _),sub_add_cancel _ _⟩
 exact Ideal.mem_sup_left ((sup_le_sup (le_sup_right:B≤P⊔B) le_rfl) hu)
end Aster71.Trace
end
set_option linter.all false
set_option Elab.async false
/- AsterScalarRank71 -/
section SurfaceRankProof
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
def Trace.Cut(k:Type)[Field k][Algebra (Polynomial k) E]
  (D:Ideal (MvPolynomial Coord E))(U:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E))
  (R:MvPolynomial Coord E)(m:ℕ):Prop:=
 ∀G:Ideal (MvPolynomial Coord E),G.IsPrime→G≤D →
  (∀S∈D,ShortEq k S→ S∈G)→R∈G→Tangent U G→dim G≤ m+1
theorem Reconstruction.orbit_rank
  (g:Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(scalarMotion d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':ShortEq k R)
  (hcut:Trace.Cut k (RingHom.ker φ) ((scalarMotion d R).differential d)
   ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=newPoint E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hr.bounds.2.2.1
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,ShortEq k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 3 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (scalarMotion d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (MvPolynomial.X 0)=_
  rw[newPoint_var]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 apply hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
 intro p hp'
 rw[RingHom.mem_ker] at hp' ⊢
 rw[hor.coeff,hp',map_zero,mul_zero]
end Aster71
end
end SurfaceRankProof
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
theorem Trace.closed(h:Trace B₀ D T j₀ l s v₀ 79366)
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
  exact_mod_cast (show T.card*l≤79366 from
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
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 linarith only[show 0<L*(w:ℚ) by positivity]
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
theorem Trace.long[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ 79366)
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75318)
  (hs:96≤ s)(hv:96≤v₀)(hs':s≤438)(hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1610000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤210)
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
 have hlen:4048*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75318*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:Still (M.differential d) D (4048*t) H:=
  h.still hfee ht' (by omega) (hjet.check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.thickened (hreg z hz).velocity _) hc.deriv
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.tangent_small hc hz hs hv (by decide) (by omega) hjet.values
 by_cases hmid:affineDegree D≤8150*affineDegree G
 · exact h.tangent_mid hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hmid hs hv (by decide)
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤4048*t*8150:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  exact(total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
 calc
  _≤((4048*t*8150:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=((4048*t:ℕ):ℚ)*(8150*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
end Aster71
end
end
