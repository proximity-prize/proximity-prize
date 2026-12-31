import ProximityPrize.SubmissionLower.Slateord7_6
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{b s v l k n r t:ℕ}
 {G:MvPolynomial Coord E}{P I:Ideal (MvPolynomial Coord E)}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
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
section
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

section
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

variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]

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
end
section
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
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open Module Submodule
open scoped Classical Pointwise
variable{E L:Type} [Field E][CommRing L][IsDomain L][Algebra E L]
variable{A B D:Submodule E L}{f:L →ₐ[E] E}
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
noncomputable section
namespace Aster71.Trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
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
