import ProximityPrize.SubmissionLower.AffineQuick
import ProximityPrize.SubmissionLower.SmoothSeven107
import ProximityPrize.SubmissionLower.Slateord7_3
import ProximityPrize.SubmissionLower.AffineCard
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast
section
structure SleekSeven(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:Rate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₂:(scalarMotion d Q).Small B.T 9
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).check d basis ι u n r.x∈P
variable{P₀:Ideal (MvPolynomial Coord E)}{j:K→ Coord→E}{basis:f.Basis}{v₂:ℕ}{B₁:Box Coord}
 {U:MvPolynomial Coord E}
theorem SleekSeven.reconstruct(h:SleekSeven P₀ T basis ι u d j n r B₁ l s v₂ U)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.surface):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P₀=RingHom.ker φ ∧
   Nonempty (Reconstruction φ basis ι u (scalarMotion d U) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P₀ h.heavy.prime
 have hD:φ (scalarMotion d U).D≠0:=by
  have h₀:φ (pderiv 3 U)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.surface:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end
section
variable{F₀ G₀:MvPolynomial Coord E}
open Plane
theorem swift_formula(d:Derivation ℤ E E)(F G P:MvPolynomial Coord E):
  (swift d F G).differential d P=F*dr d 1 (after 3) P+G*pderiv 3 P:=by
 simp only[swift,Motion.differential,dr_apply,one_mul,mul_add,mul_sum]
 have he (i:Coord):(if i=3 then G else F*after 3 i)*pderiv i P =
   F*(after 3 i*pderiv i P)+if i=3 then G*pderiv 3 P else 0:=by
  by_cases h:i=3
  · subst i;simp[after]
  simp[h,mul_assoc]
 simp only[he,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
 ring
theorem Plane.Quick.normal(h:Quick d R F₀ G₀ s v₀):Normal d (swift d F₀ G₀):=by
 rw[Normal,swift_formula]
 change _+G₀*pderiv 3 F₀=_
 rw[h.lower.silent Dp,mul_zero,add_zero]
 rfl
theorem Plane.Quick.invariant(h:Quick d R F₀ G₀ s v₀):
  Tangent ((swift d F₀ G₀).differential d) (Ideal.span {R}):=by
 apply Tangent.principal
 rw[swift_formula,Ideal.mem_span_singleton]
 simpa only[add_comm,mul_comm] using h.contact
theorem Plane.Quick.parallel(h:Quick d R F₀ G₀ s v₀):
  Parallel d (Ideal.span {R}) (swift d F₀ G₀) (scalarMotion d R):=by
 intro P
 have he:(scalarMotion d R).differential d P =
   pderiv 3 R*Implicit.delta d (after 3) R 3 P:=by
  simp only[scalarMotion,Implicit.motion,Implicit.delta,Motion.differential,dr_apply,mul_sum,mul_add,mul_assoc]
 rw[he,Implicit.delta_formula,swift_formula,Ideal.mem_span_singleton]
 apply dvd_trans h.contact
 refine⟨pderiv 3 R*pderiv 3 P,?_⟩
 change pderiv 3 R*pderiv 3 R*_-F₀*_=_
 ring
theorem Plane.Quick.samples(h:Quick d R F₀ G₀ s v₀){x:Coord→E}
  (ha:Aligned d x 3)(he:eval x R=0)(hn:eval x (pderiv 3 R)≠0)
  (hu:eval x (pderiv 3 (pderiv 3 R))≠0):(swift d F₀ G₀).Regular d x:=by
 have hv:eval x G₀=eval x F₀*d (x 3):=by
  have hh:=(ha.full_regular he hn).velocity 3
  change eval x (pderiv 3 R*Implicit.W d (after 3) R 3 3) =
   eval x (pderiv 3 R*pderiv 3 R)*d (x 3) at hh
  rw[eval_mul,eval_mul,mul_assoc] at hh
  replace hh:=mul_left_cancel₀ hn hh
  rw[Implicit.W,if_pos rfl,show(after 3 3:MvPolynomial Coord E)=0 by simp[after],
   mul_zero,zero_sub,map_neg] at hh
  have hc:=h.contact
  obtain⟨P,hP⟩:=hc
  have hy:=congrArg (eval x) hP
  rw[eval_add,eval_mul,eval_mul,eval_mul,he,zero_mul] at hy
  apply mul_left_cancel₀ hn
  linear_combination hy+eval x F₀*hh
 have hw (i:Coord):eval x ((swift d F₀ G₀).v i)=eval x (swift d F₀ G₀).D*d (x i):=by
  simp only[swift]
  split
  · subst i;exact hv
  rename_i hi
  have hh:=ha.trimmed i hi
  rw[freeze_full] at hh
  rw[eval_mul,hh]
 refine⟨h.regular _ he hn hu,?_,hw⟩
 have hy:(swift d F₀ G₀).differential d (swift d F₀ G₀).D =
   (swift d F₀ G₀).D*(swift d F₀ G₀).R:=h.normal
 have hy':=congrArg (eval x) hy
 rw[Motion.differential,dr_eval d _ _ x hw,eval_mul] at hy'
 exact mul_left_cancel₀ (h.regular _ he hn hu) hy'.symm
theorem quick_scale_price(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49584≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  180000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49584:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(1620000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*49584*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=1620000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem SleekSeven.quickClosed(h:SleekSeven D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:2≤v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*9*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.heavy.dim_eq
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
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq Dp he hu
  (b:=180000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hx:(2:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith)
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply quick_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
theorem Sleek.quickClosed(h:Sleek D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:2≤v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*7*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.heavy.dim_eq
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
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq Dp he hu
  (b:=180000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hx:(2:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith)
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply quick_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
variable{steps extra price:ℕ}
/-- Price the tangent degree at this row's actual weight. -/
structure RapidReserve(r:Rate) (d b s price extra steps:ℕ):Prop where
 upper:(r.c+1)*(r.surface+extra)≤price^2
 room:r.wt d+steps≤(r.x-18817)*(r.surface+extra)
 size:steps<2130706433
 positive:0<steps
 tangent:b*(r.wt d*s)≤ steps*43200
theorem RapidReserve.money(h:RapidReserve r b.d b₀ s price extra steps):
  ((r.c+1:ℚ)/l)*((↑(r.surface+extra:ℕ):ℚ)/l)≤(price:ℚ)^2/(l:ℚ)^2:=by
 rw[div_mul_div_comm,pow_two (l:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast h.upper
theorem reserveWide(hr:r.Valid b.d)(hb:b₀≤17)(hs:s≤3*b₀-5)
  (hw:7717500000*(43200+b₀*s)≤price^2*43200):
  ∃extra steps,RapidReserve r b.d b₀ s price extra steps ∧
   65000≤r.surface+extra:=by
 let t:=b₀*s
 let a:=r.surface*t/43200+1
 let e:=max a (65000-r.surface)
 let x:=r.x-18817
 have hx:0<x:=by have:=hr.bounds;unfold x;omega
 have hstep:r.surface*t≤a*43200:=by unfold a;omega
 have hcut:a*43200≤r.surface*t+43200:=by unfold a;omega
 have hc:=hr.bounds.2.2.2.2.1
 have hlim:=hr.charges.2.2.1
 have hsize:t≤782:=(Nat.mul_le_mul hb (by omega:s≤46)).trans Dp
 have ha:a≤1363:=by
  have:=Nat.mul_le_mul hr.ceiling hsize
  unfold a
  omega
 have hu:(r.c+1)*(r.surface+a)*43200≤7717500000*(43200+t):=by
  have h₀:=Nat.mul_le_mul_left (r.c+1) hcut
  have h₁:=Nat.mul_le_mul_right (43200+t) hlim.le
  nlinarith only[h₀,h₁,hc]
 have hru:=hr.charges.1.le
 rw[Nat.mul_comm r.surface] at hru
 refine⟨e,x*a,⟨?_,?_,?_,mul_pos hx (Nat.succ_pos _),?_⟩,by unfold e;omega⟩
 · apply Nat.le_of_mul_le_mul_right _ (by decide:0<43200)
   by_cases hh:65000≤r.surface+a
   · rw[show e=a by unfold e;omega]
     exact hu.trans hw
   rw[show r.surface+e=65000 by unfold e;omega]
   calc
    _≤117673*65000*43200:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _≤7717500000*43200:=by decide
    _≤7717500000*(43200+b₀*s):=Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    _≤price^2*43200:=hw
 · change r.wt b.d+x*a≤x*(r.surface+e)
   rw[Nat.mul_add x r.surface e]
   have hxa:x*a≤x*e:=Nat.mul_le_mul_left x (by unfold e;exact le_max_left ..)
   exact Nat.add_le_add hru hxa
 · have hmx:x≤37236:=(Nat.sub_le ..).trans hr.bounds.2.2.1
   exact lt_of_le_of_lt (Nat.mul_le_mul hmx ha) Dp
 calc
  _≤b₀*(x*r.surface*s):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hru)
  _=x*(r.surface*t):=by unfold t;ring
  _≤x*(a*43200):=Nat.mul_le_mul_left _ hstep
  _=x*a*43200:=by ring
theorem Heavy.rapidFresh[CharP E 2130706433]
  (spec:RapidReserve r b.d b₀ s price extra steps)
  (hh':Quick d R F₀ G₀ s v₀)(hmax':b₀≤17)
  (h:Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j₀ T 3 n)
  (hm:∀z∈T,(swift d F₀ G₀).Regular d (j₀ z))
  (hcost:65000≤r.surface+extra)
  (hs:Speeds B₀ l s v₀)(h₁:(swift d F₀ G₀).Small B₀.S s)
  (h₂:(swift d F₀ G₀).Small B₀.T v₀)
  (hv:2≤v₀)(hs':v₀≤ s)(hmax:s≤54)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤28)
  (hsep:pderiv 3 R∉D)
  (hf:(swift d F₀ G₀).check d b ι u n r.x∉Ideal.span {R}):
  Tangent ((swift d F₀ G₀).differential d) D∧(swift d F₀ G₀).check d b ι u n r.x∈D:=by
 let M₀:=swift d F₀ G₀
 let Q:=M₀.check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hw:18817<r.x:=by omega
 have he:=spec.room
 generalize hδ:(18817:ℕ)=δ₁ at hw he
 have hc:=Motion.controlled h₁ h₂ hm
 have hQ:Still (M₀.differential d) D steps Q:=h.still hfee
  (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) hc.deriv
 refine⟨?_,hQ 0 spec.positive⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  hh'.invariant
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤43200
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤43200:=by exact_mod_cast hF'.trans hl
   have ht':Tariff B₀ s v₀ F 64800:=by
    constructor
    · rw[hs.first]
      exact(WeightCap.of_total hh).mono (by omega)
    rw[hs.second]
    exact(weight_ordinary (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.still ht' (t:=1) Dp (by omega)
    (fun z hz=>thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
 have hd:Q.totalDegree≤r.wt b.d*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  exact total_of_cap ht'
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*43200:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))
theorem JetData.rapid_surface7[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:90000000000000000≤T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ 6 s v₀)
  (hdeg:Law R 3 b₀ 7)(hq':Quick d R F₀ G₀ s v₀)(hmax:b₀≤17)
  (hu':∀z∈T,eval (j₀ z) (pderiv 3 (pderiv 3 R))≠0)
  (hv₀:2≤v₀)(hs':v₀≤ s)(hmax':s≤3*b₀-5)
  (hw:7717500000*(43200+b₀*s)≤price^2*43200):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (((price:ℕ):ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(scalarMotion d R).Small Fin.val 9:=hdeg.second Dp
 have hf:=h.ambientFresh hb hr ⟨by omega,Or.inr ht⟩ hq (hdeg.ordinary.trans (by omega:b₀≤28))
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(swift d F₀ G₀).Small B₀.S s:=by
  rw[hs.first];exact hq'.first
 have h₂:(swift d F₀ G₀).Small B₀.T v₀:=by
  rw[hs.second];exact hq'.second
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hquick:=fun z hz=>hq'.samples (h.aligned z hz) (hv z hz) (ha z hz) (hu' z hz)
 have hc':=(swift d F₀ G₀).onCurve hquick h.init h.constant h.unit h.char h.fresh
  h.inside h.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 have hcurve:RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c:ℚ)/6):=by
  refine hc'.all hr (by omega) (by omega) ?_
  simpa only[Motion.flow,swift,eval_X] using h.values
 obtain⟨extra,steps,spec,hcost⟩:=reserveWide (b₀:=b₀) hr hmax hmax' hw
 refine RateCap.mono ?_ (spec.money (l:=6))
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s v₀ 6 ((r.c+1:ℚ)/6) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hsep':F₀∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>(hquick z (hu hz)).unit (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.bounds;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hhP:Ideal.span {R}≤P) (hu:pderiv 3 R∉P) (hf₀:F₀∉P)
   (htan:Tangent ((swift d F₀ G₀).differential d) P):
   (swift d F₀ G₀).check d b ι (ν Polynomial.X) n r.x∈P↔
   (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∈P:=
  hq'.parallel.check hp hhP hf₀ (hp.mul_notMem hu hu) htan
   hq'.normal (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
 have hzero:=hq'.invariant
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq) le_rfl
  (fun hx=>hsep (hD hx)) (fun hx=>hsep' (hD hx)) hzero).mp hf
 have hr':=fun z hz=>hquick z (hu hz)
 obtain⟨htan,hsing⟩:=hH.rapidFresh spec hq' hmax hr (by omega) (h.sub hu (le_refl 3))
  hr' hcost hs h₁ h₂ hv₀ hs' (by omega) hD' hq hdeg.ordinary (by omega) hsep haux
 have hI:SleekSeven D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R:=
  ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,hq'.parallel.tangent hp hD hsep' htan,
   (hcomp _ hp hD hsep hsep' htan).mp hsing⟩
 exact hI.quickClosed hι hb.deriv hb.char hr (by omega) hb.upper hv₀ Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
theorem JetData.rapid_surface[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:60000000000000000≤T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ 6 s v₀)
  (hdeg:Law R 3 b₀ 6)(hq':Quick d R F₀ G₀ s v₀)(hmax:b₀≤17)
  (hu':∀z∈T,eval (j₀ z) (pderiv 3 (pderiv 3 R))≠0)
  (hv₀:2≤v₀)(hs':v₀≤ s)(hmax':s≤3*b₀-5)
  (hw:7717500000*(43200+b₀*s)≤price^2*43200):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (((price:ℕ):ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(scalarMotion d R).Small Fin.val 7:=hdeg.second Dp
 have hf:=h.ambientFresh hb hr ⟨ht,Or.inl Dp⟩ hq (hdeg.ordinary.trans (by omega:b₀≤28))
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(swift d F₀ G₀).Small B₀.S s:=by
  rw[hs.first];exact hq'.first
 have h₂:(swift d F₀ G₀).Small B₀.T v₀:=by
  rw[hs.second];exact hq'.second
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hquick:=fun z hz=>hq'.samples (h.aligned z hz) (hv z hz) (ha z hz) (hu' z hz)
 have hc':=(swift d F₀ G₀).onCurve hquick h.init h.constant h.unit h.char h.fresh
  h.inside h.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 have hcurve:RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c:ℚ)/6):=by
  refine hc'.all hr (by omega) (by omega) ?_
  simpa only[Motion.flow,swift,eval_X] using h.values
 obtain⟨extra,steps,spec,hcost⟩:=reserveWide (b₀:=b₀) hr hmax hmax' hw
 refine RateCap.mono ?_ (spec.money (l:=6))
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s v₀ 6 ((r.c+1:ℚ)/6) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hsep':F₀∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>(hquick z (hu hz)).unit (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.bounds;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hhP:Ideal.span {R}≤P) (hu:pderiv 3 R∉P) (hf₀:F₀∉P)
   (htan:Tangent ((swift d F₀ G₀).differential d) P):
   (swift d F₀ G₀).check d b ι (ν Polynomial.X) n r.x∈P↔
   (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∈P:=
  hq'.parallel.check hp hhP hf₀ (hp.mul_notMem hu hu) htan
   hq'.normal (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
 have hzero:=hq'.invariant
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq) le_rfl
  (fun hx=>hsep (hD hx)) (fun hx=>hsep' (hD hx)) hzero).mp hf
 have hr':=fun z hz=>hquick z (hu hz)
 obtain⟨htan,hsing⟩:=hH.rapidFresh spec hq' hmax hr (by omega) (h.sub hu (le_refl 3))
  hr' hcost hs h₁ h₂ hv₀ hs' (by omega) hD' hq hdeg.ordinary (by omega) hsep haux
 have hI:Sleek D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R:=
  ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,hq'.parallel.tangent hp hD hsep' htan,
   (hcomp _ hp hD hsep hsep' htan).mp hsing⟩
 exact hI.quickClosed hι hb.deriv hb.char hr (by omega) hb.upper hv₀ Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
end
end Aster71
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{σ:Scheme}
open Plane
structure Path(σ:Scheme) (φ:MvPolynomial Coord E →ₐ[E] Φ) (δ:Derivation ℤ Φ Φ)
  (d₀:Derivation ℤ E E)(H:MvPolynomial Coord E)(b:ℕ):Prop where
 follows:Follows φ H d₀ δ
 mult:Plane.Multiplicity φ δ (stride σ)
 rapid:σ.2=true→ ∃R V,Quick d₀ H R V
  (horizontalFast σ.1.1 σ.1.2.1 σ.1.2.2 b) (verticalFast σ.1.2.1 σ.1.2.2)
 low:8≤b
 high:b≤17
theorem disc_degree(hh:DoubleCut.topPair H=2):
  (middle H^2-pderiv 3 (pderiv 3 H)*rootPart H).degreeOf 2≤2:=by
 have hw:WeightCap DoubleCut.tag 2 H:=Finset.sup_le_iff.mp hh.le
 obtain⟨ha,hb,hc⟩:=quad_ranges hw Dp
 have he:WeightCap DoubleCut.tag 2 (middle H^2-pderiv 3 (pderiv 3 H)*rootPart H):=by
  rw[sq]
  exact(hb.mul hb).sub (ha.mul hc)
 apply degreeOf_le_iff.mpr
 intro ν hν
 have hh:=he ν hν
 rw[DoubleCut.tag_eq] at hh
 omega
theorem choice(χ:ℕ)(hχ:χ<30){r₂:ℕ}(htop:DoubleCut.topPair H=r₂)(hh:Full family J H b 6 I₀)(g:Concrete k₀ family J)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hc:H.degreeOf 3=2)(hn:pderiv 3 (pderiv 3 H)≠0)
  (hl:8≤b)(hu:b≤17)
  (hlow:r₂=2→(χ=14∨χ=15∨χ=24)→ b=12→ WeightCap Bevel.slope 15 H)
  (hlow13:r₂=2→χ=24→ b=13→ WeightCap Bevel.slope 16 H):
  ∃(q m:Bool) (δ:Derivation ℤ Φ Φ),Path ((χ,r₂,if q=true∧r₂=2 then m else false),q) φ δ g.d H b:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 by_cases hm:Plane.Multiplicity φ δ 2
 · exact⟨false,false,δ,hd,by simpa[stride,Nat.not_le_of_lt hχ] using hm,fun h=>by contradiction,hl,hu⟩
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨z,hz,ht,hs⟩:∃z,δ z=0∧Transcendental (base φ 2) z ∧
   Plane.axis φ 2∈IntermediateField.adjoin (base φ 2) {z}:=by
  by_contra! h
  exact hm (Plane.double h)
 obtain⟨D₀,hflow,hhz⟩:=Plane.has_flow hd hsep
 have hw:WeightCap Fin.val 6 H:=Finset.sup_le_iff.mp hh.index.le
 by_cases hr:r₂=2
 · rw[hr] at htop ⊢
   by_cases ht₀:(χ=14∨χ=15∨χ=24)∧b=12
   · obtain⟨R,V,s,t,hq,hw'⟩:=hflow.edge hφ hf hsep hc hn
      (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) ht₀.2 (hlow hr ht₀.1 ht₀.2) (disc_degree htop)
     rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
       rw[ht₀.2] at hq
       rcases ht₀.1 with hx|hx|hx<;>rw[hx,ht₀.2]<;>exact hq
     refine⟨true,true,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
     rw[ht₀.2] at hq
     rcases ht₀.1 with hx|hx|hx<;>rw[hx,ht₀.2]<;>exact hq
   by_cases ht13:χ=24∧b=13
   · obtain⟨R,V,s,t,hq,hw'⟩:=hflow.edge13 hφ hf hsep hc hn
      (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) ht13.2 (hlow13 hr ht13.1 ht13.2) (disc_degree htop)
     rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
       rw[ht13.2] at hq
       rw[ht13.1,ht13.2]<;>exact hq
     refine⟨true,true,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
     rw[ht13.2] at hq
     rw[ht13.1,ht13.2]<;>exact hq
   obtain⟨R,V,s,t,hq,hw'⟩:=hflow.quick hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) (disc_degree htop)
   rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
     simpa[horizontalFast,verticalFast,ht₀,ht13,max_eq_right (by omega:3≤3*b-5)] using hq
   refine⟨true,true,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
   simpa[horizontalFast,verticalFast,ht₀,ht13,max_eq_right (by omega:3≤2*b-5)] using hq
 by_cases hp3:r₂=3∧12≤b
 · obtain⟨R,V,hq⟩:=hflow.cubic hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) hp3.2 (htop.trans hp3.1)
   refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
   simpa[horizontalFast,verticalFast,hp3.1,hp3.2,max_eq_right (by omega:3≤3*b-10)] using hq
 by_cases hp9:r₂=3∧9≤b
 · obtain⟨R,V,hq⟩:=hflow.cubicLow hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) hp9.2 (htop.trans hp9.1)
   refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
   simpa[horizontalFast,verticalFast,hp9.1,hp9.2,show ¬12≤b by omega,max_eq_right (by omega:3≤3*b-9)] using hq
 obtain⟨R,V,hq⟩:=hflow.rapid hφ hf hsep hc hn
  (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp)
 refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,hq.lower,?_,?_,hq.regular,hq.contact⟩,hl,hu⟩
 · simpa[horizontalFast,hr,hp3,hp9,max_eq_right (by omega:3≤3*b-5)] using hq.first
 simpa[verticalFast,hr] using hq.second
theorem rapid_rates{χ r₂:ℕ}{m:Bool}{R V:MvPolynomial Coord E}
  (h:Full family J H b 6 I₀)(g:Concrete k₀ family J)
  (hx:Tile B₁ (horizontalFast χ r₂ m b) (verticalFast r₂ m))
  (ht:60000000000000000≤I₀.card)(hr:ShortEq k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hq:Quick g.d H R V (horizontalFast χ r₂ m b) (verticalFast r₂ m))(hl:8≤b)(hu:b≤17):
  B₁.Scene H I₀ J (fun _=>1) (((fastWage (b*horizontalFast χ r₂ m b):ℕ):ℚ)^2/(6:ℚ)^2) (117673/(6:ℚ)):=by
 have hl₀:2≤verticalFast r₂ m:=by unfold verticalFast;split_ifs<;>omega
 have hs₀:verticalFast r₂ m≤horizontalFast χ r₂ m b:=by unfold verticalFast horizontalFast;split_ifs<;>omega
 have hu₀:horizontalFast χ r₂ m b≤3*b-5:=by unfold horizontalFast;split_ifs<;>omega
 have hm:=h.model hx.toRoom
 have h₁:∀z∈I₀,H∈thick (J z) 1:=fun z hz=>by
  rw[thick_one,aeval_eq_eval];exact h.vanishes z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 have hj:=g.jets_at h.inside
 have h₂':=hj.rapid_surface g.properties g.rates ht h.prime hr h.vanishes he hx.speed hm.law
  hq hu he₂ hl₀ hs₀ hu₀
  (fastWage_bound _ ((Nat.mul_le_mul hu (show horizontalFast χ r₂ m b≤46 by omega)).trans Dp))
 have hw':=fastWage_pos (b*horizontalFast χ r₂ m b)
 refine⟨h.prime,hx.toStandard,h₁,h₂,h₂',?_,by positivity,by positivity⟩
 have hquick:=fun z hz=>hq.samples (hj.aligned z hz) (h.vanishes z hz) (he z hz) (he₂ z hz)
 have hc':=(swift g.d R V).onCurve hquick hj.init hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hx.speed.pos (by rw[hx.speed.first];exact hq.first)
   (by rw[hx.speed.second];exact hq.second) hx.speed.horizontal hx.speed.vertical
 have hb:=g.rates.bounds
 have hc:RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((g.rate.c:ℚ)/6):=by
  refine hc'.all g.rates (by omega) (by omega) ?_
  simpa only[Motion.flow,swift,eval_X] using hj.values
 have hn:g.rate.c≤117673:=by omega
 exact hc.mono (by gcongr;exact_mod_cast hn)
theorem fuel_le(hx:floorCash u₁≤fuel σ b u₁):
  1000000*((fuel σ b u₁:ℚ)+18)+Layers.discard b u₁≤budget σ b u₁:=by
 have h:720*(1000000*(fuel σ b u₁+18))+Tests.fee b u₁ b u₁≤720*budget σ b u₁:=by
  unfold fuel at *
  unfold floorCash at hx
  split at hx<;>omega
 have h':720*(1000000*((fuel σ b u₁:ℚ)+18))+(Tests.fee b u₁ b u₁:ℚ)≤720*(budget σ b u₁:ℚ):=by
  exact_mod_cast h
 rw[fee_eq] at h'
 unfold Layers.discard
 linarith only[h']
theorem clear_price(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁):
  1000000*((fuel σ b u₁:ℚ)+18)<(clearSet H J I₀).card ∧
  60000000000000000≤(clearSet H J I₀).card ∧
   (vertical u₁≤7∨90000000000000000≤(clearSet H J I₀).card):=by
 have hs:=h.singular g.toSetup
 have hc:((I₀.filter (fun z=>eval (J z) (pderiv 3 H)=0)).card:ℚ) +
   (clearSet H J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 H)=0)
 have ht:1000000*((fuel σ b u₁:ℚ)+18)<(clearSet H J I₀).card:=by
  have hv:(budget σ b u₁:ℚ)<I₀.card:=by exact_mod_cast hn
  linarith only[hs,hc,fuel_le hx,hv]
 refine⟨ht,?_⟩
 have h₁:1000000*(fuel σ b u₁+18)<(clearSet H J I₀).card:=by exact_mod_cast ht
 unfold floorCash at hx
 split at hx
 next he=>exact⟨by omega,Or.inl (by rw[he];decide)⟩
 exact⟨by omega,Or.inr (by omega)⟩
theorem regular(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (h₆:u₁=6)(hp₂:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (lengthX σ b u₁) (height σ u₁) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117673/6):=by
 have hs:clearSet H J I₀⊆I₀:=filter_subset _ _
 have ht:=(clear_price h g hn hx).2
 have hh:=h.restrict hs (card_pos.mp (by have:=ht.1;omega))
 have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=bounds hp
 have had:0<height σ u₁∧height σ u₁<lengthX σ b u₁:=by
  unfold height lengthX
  have:=hp₂.low
  unfold verticalFast horizontalFast
  split_ifs<;>omega
 obtain⟨B,hB⟩:=tile had.1 had.2
 have hT:B.Scene H (clearSet H J I₀) J (fun _=>1)
   (((wage σ b u₁:ℚ)^2)/(6:ℚ)^2) (117673/(6:ℚ)):=by
  unfold height lengthX at hB
  unfold wage lengthX
  split
  next ht'=>
   obtain⟨R,V,hq⟩:=hp₂.rapid ht'
   subst u₁
   rw[if_pos ht',if_pos ht'] at hB
   exact rapid_rates (χ:=σ.1.1) hh g hB ht.1 hr he (fun z hz=>he₂ z (hs hz)) hq hp₂.low hp₂.high
  next ht'=>
   rw[if_neg ht',if_neg ht'] at hB
   refine tile_rates hh g hp hB (by have:=ht.1;omega) ?_ hr he
   have hb:=hp₂.high
   rw[h₆]
   norm_num[vertical]
   omega
 obtain⟨v,hv⟩:=has_setting (A₀:=((wage σ b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) Dp (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
theorem price_rule(hx:Tile B₁ (lengthX σ b u₁) (height σ u₁))(a w:ℕ):
  ticket B₁ 6 b u₁ ((wage σ b u₁:ℚ)^2) a w=cost σ b u₁ a w:=by
 unfold ticket Aster71.Layers.charge cost
 rw[hx.x,hx.y]
 unfold Census.mixed
 push_cast
 ring
theorem selectD{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*stride σ*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<shared l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.follows
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (stride σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu':6*n<6*stride σ*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[price_rule hB,price_rule hB] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem selectDF{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*stride σ*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<sharpened l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.follows
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (stride σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu':6*n<6*stride σ*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 rw[price_rule hB,price_rule hB] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem choice7(χ:ℕ)(hχ:χ<30)(hW:Banner.width H=7)(hh:Full family J H b 7 I₀)(g:Concrete k₀ family J)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hc:H.degreeOf 3=2)(hn:pderiv 3 (pderiv 3 H)≠0)
  (hl:8≤b)(hu:b≤17)
  :∃(q:Bool) (δ:Derivation ℤ Φ Φ),Path ((χ,4,true),q) φ δ g.d H b:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 by_cases hm:Plane.Multiplicity φ δ 2
 · exact⟨false,δ,hd,by simpa[stride,Nat.not_le_of_lt hχ] using hm,fun h=>by contradiction,hl,hu⟩
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨z,hz,ht,hs⟩:∃z,δ z=0∧Transcendental (base φ 2) z ∧
   Plane.axis φ 2∈IntermediateField.adjoin (base φ 2) {z}:=by
  by_contra! h
  exact hm (Plane.double h)
 obtain⟨D₀,hflow,hhz⟩:=Plane.has_flow hd hsep
 have hw:WeightCap Fin.val 7 H:=Finset.sup_le_iff.mp hh.index.le
 obtain⟨R,V,hq⟩:=hflow.rapid7 hφ hf hsep hc hn
  (hhz _ hz) ht hs hw hh.degree.le hW hl (hu.trans Dp)
 refine⟨true,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
 simpa[horizontalFast,verticalFast,max_eq_right (by omega:4≤3*b-5)] using hq
theorem rapid_rates7{χ r₂:ℕ}{m:Bool}{R V:MvPolynomial Coord E}
  (h:Full family J H b 7 I₀)(g:Concrete k₀ family J)
  (hx:Tile B₁ (horizontalFast χ r₂ m b) (verticalFast r₂ m))
  (ht:90000000000000000≤I₀.card)(hr:ShortEq k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hq:Quick g.d H R V (horizontalFast χ r₂ m b) (verticalFast r₂ m))(hl:8≤b)(hu:b≤17):
  B₁.Scene H I₀ J (fun _=>1) (((fastWage (b*horizontalFast χ r₂ m b):ℕ):ℚ)^2/(6:ℚ)^2) (117673/(6:ℚ)):=by
 have hl₀:2≤verticalFast r₂ m:=by unfold verticalFast;split_ifs<;>omega
 have hs₀:verticalFast r₂ m≤horizontalFast χ r₂ m b:=by unfold verticalFast horizontalFast;split_ifs<;>omega
 have hu₀:horizontalFast χ r₂ m b≤3*b-5:=by unfold horizontalFast;split_ifs<;>omega
 have hm:=h.model hx.toRoom
 have h₁:∀z∈I₀,H∈thick (J z) 1:=fun z hz=>by
  rw[thick_one,aeval_eq_eval];exact h.vanishes z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 have hj:=g.jets_at h.inside
 have h₂':=hj.rapid_surface7 g.properties g.rates ht h.prime hr h.vanishes he hx.speed hm.law
  hq hu he₂ hl₀ hs₀ hu₀
  (fastWage_bound _ ((Nat.mul_le_mul hu (show horizontalFast χ r₂ m b≤46 by omega)).trans Dp))
 have hw':=fastWage_pos (b*horizontalFast χ r₂ m b)
 refine⟨h.prime,hx.toStandard,h₁,h₂,h₂',?_,by positivity,by positivity⟩
 have hquick:=fun z hz=>hq.samples (hj.aligned z hz) (h.vanishes z hz) (he z hz) (he₂ z hz)
 have hc':=(swift g.d R V).onCurve hquick hj.init hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hx.speed.pos (by rw[hx.speed.first];exact hq.first)
   (by rw[hx.speed.second];exact hq.second) hx.speed.horizontal hx.speed.vertical
 have hb:=g.rates.bounds
 have hc:RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((g.rate.c:ℚ)/6):=by
  refine hc'.all g.rates (by omega) (by omega) ?_
  simpa only[Motion.flow,swift,eval_X] using hj.values
 have hn:g.rate.c≤117673:=by omega
 exact hc.mono (by gcongr;exact_mod_cast hn)
theorem regular7(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (h₇:u₁=7)(hp₂:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (lengthX σ b u₁) (height σ u₁) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117673/6):=by
 have hs:clearSet H J I₀⊆I₀:=filter_subset _ _
 have ht:=(clear_price h g hn hx).2
 have hh:=h.restrict hs (card_pos.mp (by have:=ht.1;omega))
 have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=bounds hp
 have had:0<height σ u₁∧height σ u₁<lengthX σ b u₁:=by
  unfold height lengthX
  have:=hp₂.low
  unfold verticalFast horizontalFast
  split_ifs<;>omega
 obtain⟨B,hB⟩:=tile had.1 had.2
 have hT:B.Scene H (clearSet H J I₀) J (fun _=>1)
   (((wage σ b u₁:ℚ)^2)/(6:ℚ)^2) (117673/(6:ℚ)):=by
  unfold height lengthX at hB
  unfold wage lengthX
  split
  next ht'=>
   obtain⟨R,V,hq⟩:=hp₂.rapid ht'
   subst u₁
   rw[if_pos ht',if_pos ht'] at hB
   exact rapid_rates7 (χ:=σ.1.1) hh g hB (ht.2.resolve_left Dp) hr he (fun z hz=>he₂ z (hs hz)) hq hp₂.low hp₂.high
  next ht'=>
   rw[if_neg ht',if_neg ht'] at hB
   refine tile_rates hh g hp hB (by have:=ht.1;omega) ?_ hr he
   have hb:=hp₂.high
   rw[h₇]
   norm_num[vertical]
   omega
 obtain⟨v,hv⟩:=has_setting (A₀:=((wage σ b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) Dp (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
theorem selectSeven(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hW:Banner.width H=u₁)(h₇:u₁=7)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*stride σ*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<shared l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.follows
 obtain⟨B,v,hB,hSet⟩:=regular7 hh g hn hx hp hr h₇ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (stride σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu₀':Banner.width H*n<6*stride σ*(k+1):=by rw[hW];exact hu
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu₀' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[price_rule hB,price_rule hB] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem selectSevenF(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hW:Banner.width H=u₁)(h₇:u₁=7)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*stride σ*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<sharpened l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.follows
 obtain⟨B,v,hB,hSet⟩:=regular7 hh g hn hx hp hr h₇ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (stride σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu₀':Banner.width H*n<6*stride σ*(k+1):=by rw[hW];exact hu
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu₀' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 rw[price_rule hB,price_rule hB] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
end Aster71.Swell.Affine
end
end
end
