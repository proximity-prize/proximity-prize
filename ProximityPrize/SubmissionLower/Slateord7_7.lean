import ProximityPrize.SubmissionLower.Arc013
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
/-! Partial differentiation and prolongation preserve the ordinary and
coefficient degree bounds needed for continuing the short equation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
def ayJ(k:Type)[Field k][Algebra (Polynomial k) E](w:ℕ)
  (R:MvPolynomial Coord E):Prop:=
 ∀i,∃p:Polynomial k,p.natDegree≤w∧algebraMap (Polynomial k) E p=R.coeff i
theorem aze(h:Height h₀ w₀ Z₀):ayJ k w₀ (MvPolynomial.map ν Z₀):=by
 intro i
 refine⟨Z₀.coeff i,?_,(coeff_map ..).symm⟩
 by_cases hi:i∈Z₀.support
 · exact(Nat.le_add_right _ _).trans (h _ hi)
 · rw[notMem_support_iff.mp hi,Polynomial.natDegree_zero];omega
theorem ayJ.zero:ayJ k w₀ (0:MvPolynomial Coord E):=
 fun i=>⟨0,by simp,by simp⟩
theorem ayJ.add(h:ayJ k w₀ R)(g:ayJ k w₀ S):
  ayJ k w₀ (R+S):=by
 intro i
 obtain⟨p,hp,hp'⟩:=h i
 obtain⟨q,hq,hq'⟩:=g i
 exact⟨p+q,Polynomial.natDegree_add_le_of_degree_le hp hq,by rw[map_add,hp',hq',MvPolynomial.coeff_add]⟩
theorem ayJ.sum{F:Coord→MvPolynomial Coord E}
  (h:∀i,ayJ k w₀ (F i)):ayJ k w₀ (∑i,F i):=by
 induction (univ:Finset Coord) using Finset.induction_on with
 | empty=>rw[sum_empty];exact ayJ.zero
 | @insert i s hi ih=>rw[sum_insert hi];exact(h i).add ih
theorem ayJ.pd(h:ayJ k w₀ R)(i:Coord):
  ayJ k w₀ (pderiv i R):=by
 intro j
 obtain⟨p,hp,hp'⟩:=h (j+Finsupp.single i 1)
 refine⟨p*((j i+1:ℕ):Polynomial k),?_,?_⟩
 · exact(Polynomial.natDegree_mul_le ..).trans (by rw[Polynomial.natDegree_natCast,add_zero];exact hp)
 · rw[map_mul,hp',map_natCast,coeff_pderiv,Nat.cast_add,Nat.cast_one]
theorem ayJ.var(h:ayJ k w₀ R)(i:Coord):
  ayJ k w₀ (MvPolynomial.X i*R):=by
 intro j
 rw[coeff_X_mul']
 split
 · exact h _
 · exact⟨0,by simp,by simp⟩
theorem ayJ.avC(h:ayJ k w₀ R)(hd:afS k d)(i:Coord):
  ayJ k w₀ (dr d 1 (after i) R):=by
 rw[aeJ,one_mul]
 refine ayJ.add ?_ (ayJ.sum ?_)
 · intro j
   obtain⟨p,hp,hp'⟩:=h j
   exact⟨Polynomial.derivative p,(Polynomial.natDegree_derivative_le p).trans
    ((Nat.sub_le _ _).trans hp),by rw[shift_coeff,←hp',hd]⟩
 · intro j
   unfold after
   split
   · exact(h.pd j).var _
   · rw[zero_mul];exact ayJ.zero
theorem Derived.azd(h:Derived d R S)(hd:afS k d)
  (hR:ayJ k w₀ R):ayJ k w₀ S:=by
 induction h with
 | base=>exact hR
 | pd h i ih=>exact ih.pd _
 | up h i ih=>exact ih.avC hd _
theorem ayJ.ayS(h:ayJ k w₀ R):
  ∃F:MvPolynomial Coord (Polynomial k),MvPolynomial.map ν F=R ∧
   ∀i,(F.coeff i).natDegree≤w₀:=by
 have he:R∈Set.range (MvPolynomial.map ν):=by
  rw[mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain⟨i,_,rfl⟩:=mem_coeffs_iff.mp hc
  obtain⟨p,_,hp⟩:=h i
  exact⟨p,hp⟩
 obtain⟨F,rfl⟩:=he
 refine⟨F,rfl,fun i=> ?_⟩
 obtain⟨p,hp,hp'⟩:=h i
 rw[coeff_map] at hp'
 rwa[←IsFractionRing.injective (Polynomial k) E hp']
theorem Derived.total(h:Derived d R S)(hR:R.totalDegree≤w₀):
  S.totalDegree≤w₀:=by
 suffices abo (fun _=>1) w₀ S from acP this
 induction h with
 | base=>exact abo.acJ hR
 | pd h i ih=>exact(ih.pd i).mono (Nat.sub_le _ _)
 | up h i ih=>exact adX d _ _ abo.one (adL i) ih
theorem ayJ.short(h:ayJ k w₀ R)
  (hw:w₀≤1100000000)(ht:R.totalDegree≤251):aeU k R:=by
 obtain⟨F,rfl,hF⟩:=h.ayS
 have hf:F.support=(MvPolynomial.map ν F).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤251:=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine⟨F,1044,1135000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':abo Fin.val (251*3) (MvPolynomial.map ν F):=
    (agO (k:=3) (fun j:Coord=>by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega
theorem Derived.short(h:Derived d R S)(hd:afS k d)
  (hR:ayJ k w₀ R)(hw:w₀≤1100000000)(ht:R.totalDegree≤251):
  aeU k S:=(h.azd hd hR).short hw (h.total ht)
end aaa
end
/-! Exclusion of the scalar invariant surface obstruction using
the one-free-coordinate rank and the uniform local lower bound. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem azi(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49584≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49584:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(270000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*49584*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=270000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem Invariant.closed(h:Invariant D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 have ht:=hr.aay.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*v₀*L):=by
  refine g.agG hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.agl.prime h.agl.dim_eq Dp he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply azi _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end aaa
end
/-! Strong surface tariff in the presence of a second independent
physical equation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀ b₀:ℕ}
 [Infinite E]
theorem afR.solid[CharP E 2130706433]
  (h:afR f ι (ν Polynomial.X) d j₀ T 3 n)(hs:af0 B₀ l s v₀)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hl:l≤49584)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hQ:Law R 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)
  (hi:3∈R.vars)(bmax:b₀≤251)(hq:Prime R)
  (hR:ayJ k h₀ R)(h₀':h₀≤1100000000)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652∧aeU k F ∧
   ∀z∈T,eval (j₀ z) F=0):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (7732000000/(l:ℚ)^2):=by
 obtain⟨F,hF,hF',hS,hFs⟩:=haux
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.aay.2.2.2.1
 have ht:=hr.aay.2.2.2.2.2.1
 refine h.avN hs hr (by omega) (by omega) (by omega) (p:=2130706433)
  Dp hQ hb hw hi bmax hq ⟨F,hF,hF',hFs⟩ ?_
 intro P hP T' hT R' hder he
 have hmem:F∈P:=he.agl.contains (hs.avy F)
  (t:=1) Dp (by omega)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact hFs _ (hT hz)))
 refine he.closed hι hd hchar hr hn hn' hs.index hl h3 hs.second ?_ hs.vertical
  (hder.short hd hR h₀' (hQ.agv.trans bmax))
  (af8 hP (hR.short h₀' (hQ.agv.trans bmax)) hq hF hmem (Or.inl hS))
 · intro i
   rwa[hs.first,mul_one]
end aaa
end
end
section
/-! Linear laws A R+Q use a fourth coordinate J=(∂₂A)R. The graph
equation A J+(∂₂A)Q has nonzero last partial wherever A is a unit. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:aeH E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
structure Graph(E:Type) [Field E] where
 A:MvPolynomial Coord E
 Q:MvPolynomial Coord E
 lower:active A 2
 fixed:active Q 2
 azk:active (pderiv 2 A) 0
namespace Graph
variable(G:Graph E)
def a:=pderiv 2 G.A
def law:=G.A*MvPolynomial.X 3+G.Q
def eqn:=G.A*MvPolynomial.X 3+G.a*G.Q
def base(d:Derivation ℤ E E):=dr d 1 (after (2:Coord))
def last(d:Derivation ℤ E E):=
 -(base d G.a)*G.Q-MvPolynomial.X 3*(base d G.A+MvPolynomial.X 3)
  - G.a*base d G.Q-MvPolynomial.X 3*pderiv 2 G.Q
def agt(d:Derivation ℤ E E):aeH E Coord where
 D:=G.A
 R:=base d G.A+MvPolynomial.X 3
 v:= ![G.A*MvPolynomial.X 1,G.A*MvPolynomial.X 2,-G.Q,G.last d]
 value:=0
theorem azc:pderiv 3 G.law=G.A:=by
 simp[law,Derivation.leibniz,G.lower.silent (by decide:(2:Coord)<3),
  G.fixed.silent (by decide:(2:Coord)<3)]
theorem azb:pderiv 3 G.eqn=G.A:=by
 have ha:pderiv 3 G.a=0:=G.azk.silent Dp
 simp[eqn,Derivation.leibniz,G.lower.silent (by decide:(2:Coord)<3),
  G.fixed.silent (by decide:(2:Coord)<3),ha]
theorem azf(d:Derivation ℤ E E){R:MvPolynomial Coord E}(h:active R 2):
  (G.agt d).differential d R=G.A*base d R-G.Q*pderiv 2 R:=by
 simp only[aeH.differential,aeJ,base,Fin.sum_univ_succ,agt,
  Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
 have h3:pderiv (Fin.succ (Fin.succ (Fin.succ (0:Fin 1)))) R=0:=
  h.silent Dp
 rw[h3]
 change G.A*shift d R+(G.A*MvPolynomial.X 1*pderiv 0 R +
  (G.A*MvPolynomial.X 2*pderiv 1 R+(-G.Q*pderiv 2 R+G.last d*0))) =
  G.A*(1*shift d R+(MvPolynomial.X 1*pderiv 0 R +
  (MvPolynomial.X 2*pderiv 1 R+(0*pderiv 2 R+0*0))))-G.Q*pderiv 2 R
 ring
theorem ayT(d:Derivation ℤ E E):
  (G.agt d).differential d (G.agt d).D =
   (G.agt d).D*(G.agt d).R-G.eqn:=by
 change (G.agt d).differential d G.A=G.A*(base d G.A+MvPolynomial.X 3)-G.eqn
 rw[G.azf d G.lower,eqn,a]
 ring
theorem ayU(d:Derivation ℤ E E):
  (G.agt d).differential d G.eqn= -(MvPolynomial.X 3+pderiv 2 G.Q)*G.eqn:=by
 have ha:pderiv 2 G.a=0:=G.azk.silent Dp
 have hx:(G.agt d).differential d (MvPolynomial.X 3)=G.last d:=by
  rw[aeH.differential,acE]
  rfl
 rw[eqn,map_add,Derivation.leibniz,Derivation.leibniz,hx,G.azf _ G.lower,
  G.azf (R:=G.a) _ (G.azk.weaken (by decide:(0:Coord)≤2)),G.azf _ G.fixed]
 change G.A*G.last d+MvPolynomial.X 3*(G.A*base d G.A-G.Q*G.a) +
  (G.a*(G.A*base d G.Q-G.Q*pderiv 2 G.Q) +
   G.Q*(G.A*base d G.a-G.Q*pderiv 2 G.a))=_
 rw[ha,last]
 ring
theorem orbit(hd:∀c,δ (φ (C c))=φ (C (d c)))
  (hv:∀i:Coord,i<3 →
   φ ((G.agt d).v i)=φ G.A*δ (φ (MvPolynomial.X i)))
  (he:φ G.eqn=0)(hu:φ G.A≠0):
  Orbit φ (G.agt d) d δ:=by
 have hh:=awk (M:=G.agt d) hd hv G.eqn
 rw[he,G.ayU,map_mul,he,mul_zero,map_zero,mul_zero,sub_zero,G.azb] at hh
 have hi:=(mul_eq_zero.mp hh.symm).resolve_right hu
 have ho (R:MvPolynomial Coord E):
   φ ((G.agt d).differential d R)=φ (G.agt d).D*δ (φ R):=by
  apply sub_eq_zero.mp
  rw[awk (M:=G.agt d) hd hv R,hi,zero_mul]
 refine⟨ho,hu,mul_left_cancel₀ (show φ (G.agt d).D≠0 from hu) ?_⟩
 rw[←ho,G.ayT,map_sub,map_mul,he,sub_zero]
def point(x:Coord→E):Coord→E:=
 fun i=>if i=3 then eval x G.a*x 3 else x i
theorem keep{R:MvPolynomial Coord E}(h:active R 2):
  eval (G.point x) R=eval x R:=by
 apply hom_congr_vars _ _ rfl
 · ext a;simp
 intro i hi _
 have h':=h _ hi
 rw[eval_X,eval_X,point,ite_eq_right (by omega)]
theorem ayW(h:eval x G.law=0):eval (G.point x) G.eqn=0:=by
 rw[law,eval_add,eval_mul,eval_X] at h
 rw[eqn,eval_add,eval_mul,G.keep G.lower,eval_X,point,ite_eq_left rfl,
  eval_mul,G.keep (R:=G.a) (G.azk.weaken (by decide:(0:Coord)≤2)),G.keep G.fixed]
 change _+eval x G.a*eval x G.Q=0
 linear_combination (eval x G.a)*h
theorem regular(hx:Aligned d x 3)(he:eval x G.law=0)(hu:eval x G.A≠0):
  (G.agt d).Regular d (G.point x):=by
 have hv (i:Coord) (hi:i<3):
   eval (G.point x) ((G.agt d).v i)=eval (G.point x) G.A *
    d (eval (G.point x) (MvPolynomial.X i)):=by
  rw[eval_X,point,ite_eq_right hi.ne,hx i hi,G.keep G.lower]
  fin_cases i
  · change eval (G.point x) (G.A*MvPolynomial.X 1)=eval x G.A*x 1
    rw[eval_mul,G.keep G.lower,eval_X];rfl
  · change eval (G.point x) (G.A*MvPolynomial.X 2)=eval x G.A*x 2
    rw[eval_mul,G.keep G.lower,eval_X];rfl
  · change eval (G.point x) (-G.Q)=eval x G.A*x 3
    rw[eval_neg,G.keep G.fixed]
    rw[law,eval_add,eval_mul,eval_X] at he
    exact(eq_neg_of_add_eq_zero_left he).symm
  · contradiction
 have ho:=G.orbit (φ:=eval (G.point x)) (d:=d) (δ:=d)
  (fun c=>by rw[eval_C,eval_C]) hv (G.ayW he) (by rwa[G.keep G.lower])
 refine⟨ho.denom,ho.rate,fun i=> ?_⟩
 have hh:=ho.coeff (MvPolynomial.X i)
 rw[aeH.differential,acE,eval_X] at hh
 exact hh
theorem jet(h:afR f ι u d j T 3 n):afR f ι u d (G.point ∘ j) T 2 n:=by
 refine⟨h.constant,h.unit,h.char,h.ae6,h.inside,h.values,h.init,fun z hz i hi=> ?_⟩
 fin_cases i
 · exact h.aeW _ hz 0 Dp
 · exact h.aeW _ hz 1 Dp
 · contradiction
 · contradiction
end Graph
end aaa
end
end
section
/-! Sharp speeds of the polynomial motion on the fourth-coordinate graph. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:aeH E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{W:Coord→ℕ}{t:ℕ}
theorem active.azh(h:active Q 2){V:Coord→ℕ}(hQ:abo W n Q)
  (he:∀i:Coord,i≤2→V i=W i):abo V n Q:=by
 intro a ha
 have he':Finsupp.weight V a=Finsupp.weight W a:=by
  rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  refine sum_congr rfl fun i _=> ?_
  by_cases hi:a i=0
  · simp[hi]
  have hy:=h i ((mem_vars_iff_mem_support i).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hi⟩)
  rw[he _ hy]
 rw[he'];exact hQ _ ha
namespace Graph
variable(G:Graph E)
theorem ayP(d:Derivation ℤ E E)(hw₁:W 1=W 0+t)(hw₂:W 2=W 1+t)
  (hQ:abo W n Q):abo W (n+t) (base d Q):=by
 apply adX d _ _ (abo.one.mono (Nat.zero_le _)) _ hQ
 intro i
 fin_cases i
 · exact(abo.var (w:=W) (1:Coord)).mono hw₁.le
 · exact(abo.var (w:=W) (2:Coord)).mono hw₂.le
 · exact abo.zero
 · exact abo.zero
theorem charge(d:Derivation ℤ E E)(hw₁:W 1=W 0+t)(hw₂:W 2=W 1+t)
  (hw₃:W 3=s)(hw₀:W 0≤ s)(ht:t≤ s)
  (hA:abo W (s-t) G.A)(hQ:abo W (s+W 2) G.Q):
  (G.agt d).Small W s:=by
 have hx:abo W s (MvPolynomial.X 3:MvPolynomial Coord E):=
  (abo.var _).mono hw₃.le
 have hR:=((ayP d hw₁ hw₂ hA).mono (by omega:s-t+t≤ s)).add hx
 have hf:abo W (s+s) (-(base d G.a)*G.Q) ∧
   abo W (s+s) (G.a*base d G.Q):=by
  by_cases hh:W 2≤ s-t
  · have ha:abo W (s-t-W 2) G.a:=hA.pd 2
    constructor
    · exact((ayP d hw₁ hw₂ ha).neg.mul hQ).mono (by omega)
    exact(ha.mul (ayP d hw₁ hw₂ hQ)).mono (by omega)
  have hh':G.a=0:=by
   apply pderiv_eq_zero_of_notMem_vars
   intro h
   obtain⟨y,hy,hy'⟩:=an0 h
   obtain⟨a,rfl⟩:=aoo hy'
   have h':=hA _ hy
   rw[map_add,Finsupp.weight_single,one_smul] at h'
   omega
  rw[hh',map_zero,neg_zero,zero_mul,zero_mul]
  exact⟨abo.zero,abo.zero⟩
 refine⟨hA.mono (Nat.sub_le _ _),hR,?_,hw₀⟩
 intro i
 fin_cases i
 · exact(hA.mul (abo.var (1:Coord))).mono (by change _≤W 0+s;omega)
 · exact(hA.mul (abo.var (2:Coord))).mono (by change _≤W 1+s;omega)
 · change abo W (W 2+s) (-G.Q)
   exact hQ.neg.mono (by omega)
 change abo W (W 3+s) (G.last d)
 rw[hw₃,last]
 exact((hf.1.sub (hx.mul hR)).sub hf.2).sub ((hx.mul (hQ.pd 2)).mono (by omega))
structure Bounded(s v:ℕ):Prop where
 pos:0<v
 wide:v≤ s
 ayQ:G.A.totalDegree≤ s
 ayR:G.Q.totalDegree≤ s+1
 ay3:abo Fin.val (v-1) G.A
 ay4:abo Fin.val (v+2) G.Q
variable{G}
theorem Bounded.agv(h:G.Bounded s v)(d:Derivation ℤ E E):
  (G.agt d).Small (four s) s:=by
 refine G.charge (t:=0) d rfl rfl rfl (show 1≤ s from h.pos.trans_le h.wide)
  (Nat.zero_le _) ?_ ?_
 · exact G.lower.azh (abo.acJ h.ayQ)
    (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
 exact G.fixed.azh (abo.acJ h.ayR)
  (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
theorem Bounded.index(h:G.Bounded s v)(d:Derivation ℤ E E):
  (G.agt d).Small (three v) v:=by
 refine G.charge (t:=1) d rfl rfl rfl (Nat.zero_le _) h.pos ?_ ?_
 · exact G.lower.azh h.ay3 (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
 exact G.fixed.azh h.ay4 (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
end Graph
end aaa
end
end
section
/-! A graph orbit produces the ordinary derivative jet. Conversely the
last-coordinate substitution carries a scalar orbit back to the graph. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:aeH E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Graph
variable{G:Graph E}
def ayK(G:Graph E):
  MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E:=
 aeval (fun i=>if i=3 then G.a*MvPolynomial.X 3 else MvPolynomial.X i)
theorem ayM(G:Graph E)(i:Coord):
  G.ayK (MvPolynomial.X i)=if i=3 then G.a*MvPolynomial.X 3 else MvPolynomial.X i:=
 aeval_X _ _
theorem ayL(G:Graph E)(c:E):G.ayK (C c)=C c:=
 G.ayK.commutes c
theorem ayO(G:Graph E)(h:active Q 2):G.ayK Q=Q:=by
 change G.ayK.toRingHom Q=RingHom.id _ Q
 apply hom_congr_vars _ _ rfl
 · exact RingHom.ext (fun c=>G.ayL c)
 intro i hi _
 have hv:=h _ hi
 exact(G.ayM i).trans (ite_eq_right (by omega))
theorem ayN(G:Graph E):G.ayK G.eqn=G.a*G.law:=by
 rw[eqn,map_add,map_mul,G.ayM,ite_eq_left rfl,map_mul,
  G.ayO G.lower,G.ayO G.fixed,G.ayO (Q:=G.a) (acB G.lower),law]
 ring
theorem ayX(h:Orbit φ (agF d G.law) d δ)(he:φ G.law=0):
  Orbit (φ.comp G.ayK.toRingHom) (G.agt d) d δ:=by
 have hu:φ G.A≠0:=by
  have h₀:φ (pderiv 3 G.law*pderiv 3 G.law)≠0:=h.denom
  rw[map_mul,G.azc] at h₀
  exact left_ne_zero_of_mul h₀
 apply G.orbit
 · intro c
   change δ (φ (G.ayK (C c)))=φ (G.ayK (C (d c)))
   rw[G.ayL,G.ayL,h.base]
 · intro i hi
   change φ (G.ayK ((G.agt d).v i)) =
    φ (G.ayK G.A)*δ (φ (G.ayK (MvPolynomial.X i)))
   rw[G.ayO G.lower,G.ayM,ite_eq_right hi.ne]
   fin_cases i
   · change φ (G.ayK (G.A*MvPolynomial.X 1)) =
      φ G.A*δ (φ (MvPolynomial.X 0))
     rw[map_mul,G.ayO G.lower,G.ayM,ite_eq_right Dp,map_mul,h.lower 1]
     rfl
   · change φ (G.ayK (G.A*MvPolynomial.X 2)) =
      φ G.A*δ (φ (MvPolynomial.X 1))
     rw[map_mul,G.ayO G.lower,G.ayM,ite_eq_right Dp,map_mul,h.lower 2,h.lower 1]
     rfl
   · change φ (G.ayK (-G.Q))=φ G.A*δ (φ (MvPolynomial.X 2))
     rw[map_neg,G.ayO G.fixed,map_neg]
     rw[law,map_add,map_mul] at he
     rw[←eq_neg_of_add_eq_zero_left he,h.lower 3,h.lower 2]
     rfl
   · contradiction
 · change φ (G.ayK G.eqn)=0
   rw[G.ayN,map_mul,he,mul_zero]
 change φ (G.ayK G.A)≠0
 rwa[G.ayO G.lower]
def jets(φ:MvPolynomial Coord E →+* F)(δ:Derivation ℤ F F):=
 eval₂Hom (af4 φ) (fun i:Coord=>δ^[i.val] (φ (MvPolynomial.X 0)))
theorem ay6(i:Coord):
  jets φ δ (MvPolynomial.X i)=δ^[i.val] (φ (MvPolynomial.X 0)):=
 eval₂Hom_X' ..
theorem ay5(c:E):jets φ δ (C c)=φ (C c):=eval₂Hom_C ..
theorem ayY(h:Orbit φ (G.agt d) d δ){i:Coord}(hi:i<3):
  jets φ δ (MvPolynomial.X i)=φ (MvPolynomial.X i):=by
 have h₀:=h.coeff (MvPolynomial.X 0)
 have h₁:=h.coeff (MvPolynomial.X 1)
 rw[aeH.differential,acE] at h₀ h₁
 change φ (G.A*MvPolynomial.X 1)=φ G.A*δ (φ (MvPolynomial.X 0)) at h₀
 change φ (G.A*MvPolynomial.X 2)=φ G.A*δ (φ (MvPolynomial.X 1)) at h₁
 rw[map_mul] at h₀ h₁
 have hu:φ G.A≠0:=h.denom
 have ht:=mul_left_cancel₀ hu h₀
 have ht':=mul_left_cancel₀ hu h₁
 rw[ay6]
 fin_cases i
 · rfl
 · exact ht.symm
 · exact((congrArg δ ht.symm).trans ht'.symm)
 · contradiction
theorem lowers(h:Orbit φ (G.agt d) d δ)(hQ:active Q 2):jets φ δ Q=φ Q:=
 hom_congr_vars (RingHom.ext fun c=>ay5 c)
  (fun i hi _=>ayY h (by have:=hQ _ hi;omega)) rfl
theorem ay7(h:Orbit φ (G.agt d) d δ):jets φ δ G.law=0:=by
 have h₂:=h.coeff (MvPolynomial.X 2)
 rw[aeH.differential,acE] at h₂
 change φ (-G.Q)=φ G.A*δ (φ (MvPolynomial.X 2)) at h₂
 have hh:jets φ δ (MvPolynomial.X 3)=δ (φ (MvPolynomial.X 2)):=
  by
   rw[←ayY h (i:=2) Dp,ay6,ay6]
   exact Function.iterate_succ_apply' δ 2 _
 rw[law,map_add,map_mul,lowers h G.lower,lowers h G.fixed,hh,←h₂,map_neg,neg_add_cancel]
theorem restore(h:Orbit φ (G.agt d) d δ)(he:φ G.eqn=0):
  (jets φ δ).comp G.ayK.toRingHom=φ:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   change jets φ δ (G.ayK (C c))=_
   rw[G.ayL,ay5]
 intro i
 change jets φ δ (G.ayK (MvPolynomial.X i))=_
 rw[G.ayM]
 split
 · subst i
   have hu:φ G.A≠0:=h.denom
   apply mul_left_cancel₀ hu
   have hj:=ay7 h
   rw[law,map_add,map_mul,lowers h G.lower,lowers h G.fixed] at hj
   rw[eqn,map_add,map_mul,map_mul] at he
   rw[map_mul,lowers h (Q:=G.a) (acB G.lower)]
   linear_combination (φ G.a)*hj-he
 exact ayY h (by omega)
theorem azj(h:Orbit φ (G.agt d) d δ)(he:φ G.eqn=0)
  (hx:x∈zeroLocus E (RingHom.ker φ))(hu:eval x G.A≠0):
  afX φ (G.agt d) δ x:=by
 intro L hL hv hh
 refine apB hx (H:=G.eqn) he (by rwa[G.azb]) hL hv ?_
 intro i
 exact hh _ ((ayY h (i:=i.castSucc) (show i.val<3 from i.isLt)).symm.trans (ay6 _))
end Graph
end aaa
end
end
section
/-! Rank of the coefficient block for a singular invariant graph
component over a rational-function base. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem afV.ay1(g:afV φ b ι (ν Polynomial.X)
  (G.agt d) d n s)(he:afS k d)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37236):
  avV k (Graph.jets φ g.deriv) g.deriv g.num g.den:=by
 have hb:af4 (Graph.jets φ g.deriv)=af4 φ:=
  RingHom.ext fun c=>Graph.ay5 c
 have hx:Graph.jets φ g.deriv (MvPolynomial.X 0)=φ (MvPolynomial.X 0):=
  Graph.ayY g.orbit Dp
 refine⟨?_,?_,?_,?_⟩
 · rw[hb,hx]
   exact g.awu hc' he.var hf hn hs
 · rwa[hb]
 · intro c
   have hd:g.deriv (af4 φ (afd E c)) =
     af4 φ (d (afd E c)):=g.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 · intro i
   rw[hx,Graph.ay6]
theorem afV.ay2
  (g:afV φ b ι (ν Polynomial.X) (G.agt d) d n r.x)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)(hd:afS k d)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(G.agt d).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:G.eqn∈RingHom.ker φ)(hR':aeU k G.law)
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.agt d).check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(auo k E F H).toAlgebra
 have h:atz k F E H:=fun p=>aup p
 obtain⟨δ,hδ⟩:=auD F H
 let θ₀:=awo E H g.num g.den
 let θ:=θ₀.comp G.ayK
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.ay1 hd hc hι hf hp hr.aay.2.2.1
 have hker:RingHom.ker θ.toRingHom≤RingHom.ker φ:=by
  intro R h'
  have hh:Graph.jets φ g.deriv (G.ayK R)=0:=ho.specialize h h'
  have eq:=RingHom.congr_fun (Graph.restore g.orbit hR) R
  exact eq.symm.trans hh
 have hgen:θ₀ G.law=0:=
  ho.extend h hchar (Graph.ay7 g.orbit) hR'
 have hsep:Graph.jets φ g.deriv (MvPolynomial.pderiv 3 G.law)≠0:=by
  rw[G.azc,Graph.lowers g.orbit G.lower]
  exact g.orbit.denom
 have hor:Orbit θ.toRingHom (G.agt d) d δ:=
  Graph.ayX (ho.orbit h hd hδ hgen hsep) hgen
 have hθ:θ (MvPolynomial.X (G.agt d).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change awo E H _ _ (G.ayK (MvPolynomial.X 0))=_
  rw[G.ayM,ite_eq_right Dp,awp]
  change awn H g.num g.den 0=_
  rw[awn,aww,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.awf h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply axt (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
 change θ₀ (G.ayK G.eqn)=0
 rw[G.ayN,map_mul,hgen,mul_zero]
end aaa
end
end
section
/-! Clearing J from a weighted equation loses one power of A per
occurrence. The cleared degree is bounded even for huge determinants. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:aeH E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Projection
theorem back(h:active Q 2):lower E (apF 0 Q)=Q:=by
 change ((lower E).comp (apF 0)).toRingHom Q=RingHom.id _ Q
 apply hom_congr_vars _ _ rfl
 · ext a;simp[apF,lower]
 intro i hi _
 have he:=h _ hi
 fin_cases i
 · simp[apF,lower]
 · simp[apF,lower]
 · simp[apF,lower]
 · contradiction
end Projection
namespace Graph
variable{G:Graph E}{k:ℕ}
def merged(G:Graph E)(a:Coord →₀ ℕ)(c:E)(k:ℕ):=
 monomial (a.erase 3) c*(-(G.a*G.Q))^(a 3)*G.A^(k-a 3)
theorem aza(G:Graph E)(a:Coord →₀ ℕ)(c:E)(k:ℕ):
  abo (mask 2) 0 (G.merged a c k):=by
 have hu:abo (mask 2) 0 G.a:=aca.mpr (acB G.lower)
 have hv:abo (mask 2) 0 (monomial (a.erase 3) c:MvPolynomial Coord E):=by
  apply aca.mpr
  intro i hi
  by_cases he:c=0
  · simp[he] at hi
  rw[vars_monomial he] at hi
  have hi':=hi
  by_contra he
  have hi'':i=3:=by omega
  rw[hi'',Finsupp.support_erase] at hi'
  exact notMem_erase _ _ hi'
 exact((hv.mul ((hu.mul (aca.mpr G.fixed)).neg.pow (a 3))).mul
  ((aca.mpr G.lower).pow (k-a 3))).mono (by simp)
theorem Bounded.ay8(h:G.Bounded s v)(a:Coord →₀ ℕ)(c:E)
  (ha:Finsupp.weight (four s) a≤k*s):
  abo (fun _=>1) (2*(k*s)) (G.merged a c k):=by
 rw[an7] at ha
 have hs:0<s:=h.pos.trans_le h.wide
 have hh:a 3≤k:=Nat.le_of_mul_le_mul_left
  (show s*a 3≤ s*k by rw[mul_comm s k];omega) hs
 have h₀:abo (fun _=>1) (a 0+a 1+a 2)
   (monomial (a.erase 3) c:MvPolynomial Coord E):=by
  intro i hi
  have hh':=mem_singleton.mp (support_monomial_subset hi)
  subst i
  have ht:(fun _:Coord=>(1:ℕ))=four 1:=by
   funext i;fin_cases i<;>rfl
  rw[ht,an7];simp
 have h₁:abo (fun _=>1) s G.A:=abo.acJ h.ayQ
 have h₂:abo (fun _=>1) (2*s) (-(G.a*G.Q)):=
  (((h₁.pd 2).mul (abo.acJ h.ayR)).neg).mono (by omega)
 apply((h₀.mul (h₂.pow (a 3))).mul (h₁.pow (k-a 3))).mono
 rw[Nat.sub_mul,mul_left_comm (a 3) 2]
 rw[mul_comm s (a 3)] at ha
 omega
theorem ay9(G:Graph E)(a:Coord →₀ ℕ)(c:E)(h:a 3≤k):
  Ideal.Quotient.mk (Ideal.span {G.eqn}) (G.merged a c k) =
   Ideal.Quotient.mk (Ideal.span {G.eqn}) ((monomial a c)*G.A^k):=by
 let π:=Ideal.Quotient.mk (Ideal.span {G.eqn})
 have he:π (-(G.a*G.Q))=π (MvPolynomial.X 3)*π G.A:=by
  rw[←map_mul,mul_comm (MvPolynomial.X 3)]
  have hh:π G.eqn=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  change π (G.A*MvPolynomial.X 3+G.a*G.Q)=0 at hh
  rw[map_add] at hh
  rw[map_neg]
  exact(eq_neg_of_add_eq_zero_left hh).symm
 have ha:monomial a c=monomial (a.erase 3) c*MvPolynomial.X 3^(a 3):=by
  rw[←monomial_add_single]
  apply congrArg (fun y:Coord →₀ ℕ=>monomial y c)
  ext j
  by_cases hj:j=3<;>simp[hj]
 change π (G.merged a c k)=π (monomial a c*G.A^k)
 rw[merged,map_mul,map_mul,map_pow,he,map_pow,ha,map_mul,map_mul,map_pow,map_pow,
  mul_pow,←mul_assoc,mul_assoc _ (π G.A^_),←pow_add,Nat.add_sub_of_le h]
theorem Bounded.clear(h:G.Bounded s v)(hQ:abo (four s) (k*s) Q):
  ∃F,active F 2∧F.totalDegree≤2*(k*s) ∧
   F-Q*G.A^k∈Ideal.span {G.eqn}:=by
 let F:= ∑a∈Q.support,G.merged a (Q.coeff a) k
 refine⟨F,aca.mp (abo.sum fun a _=>G.aza _ _ _),
  acP (abo.sum fun a ha=>h.ay8 _ _ (hQ _ ha)),?_⟩
 apply Ideal.Quotient.eq.mp
 unfold F
 conv_rhs=>rw[as_sum Q,sum_mul]
 rw[map_sum,map_sum]
 apply sum_congr rfl
 intro i hi
 apply G.ay9 i
 have hx:=hQ _ hi
 rw[an7] at hx
 exact Nat.le_of_mul_le_mul_left (show s*i 3≤ s*k by rw[mul_comm s k];omega)
  (h.pos.trans_le h.wide)
end Graph
end aaa
end
end
section
/-! Invariance on the graph is controlled by a single equation on its
three-coordinate projection. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:aeH E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Projection
variable{D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {q t:MvPolynomial (Fin 3) E}
theorem repeated[CharP E p](hp:P.IsPrime)(he:base P=Ideal.span {q})
  (ht:D (Projection.lower E q)∉P)(hn:n<p)
  (h:af1 D P n (Projection.lower E t))(ht':t≠0):
  n*q.totalDegree≤t.totalDegree:=by
 have hq:Projection.lower E q∈P:=show q∈base P from he.symm ▸ Ideal.mem_span_singleton_self _
 induction n generalizing t with
 | zero=>simp
 | succ n ih=>
  have h₁:t∈base P:=h.now
  rw[he,Ideal.mem_span_singleton] at h₁
  obtain⟨t,rfl⟩:=h₁
  have hg:=right_ne_zero_of_mul ht'
  rw[map_mul,mul_comm] at h
  have h₂:=ih (by omega) (af1.cancel hp hq ht (ao9 hp (by omega)) h) hg
  rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul ht') hg,Nat.succ_mul]
  omega
end Projection
namespace Graph
open Projection
variable{G:Graph E}{q:MvPolynomial (Fin 3) E}{k:ℕ}{c:ℚ}
theorem tangent(G:Graph E)(d:Derivation ℤ E E):
  Tangent ((G.agt d).differential d) (Ideal.span {G.eqn}):=by
 apply Tangent.principal
 rw[G.ayU]
 exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
theorem Bounded.extend(h:G.Bounded s v)(hp:P.IsPrime)
  (hG:G.eqn∈P)(hu:G.A∉P)(he:Projection.base P=Ideal.span {q})
  (hq:(G.agt d).differential d (Projection.lower E q)∈P):
  Tangent ((G.agt d).differential d) P:=by
 let D:=(G.agt d).differential d
 have hq':Projection.lower E q∈P:=
  show q∈Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
 have hG':Ideal.span {G.eqn}≤P:=(Ideal.span_singleton_le_iff_mem _).mpr hG
 intro F hF
 have hs:0<s:=h.pos.trans_le h.wide
 obtain⟨H,hH,_,hm⟩:=h.clear (agO (W:=four s) (k:=s)
  (fun i=>by fin_cases i<;>simp[four]<;>omega) F)
 have hH':apF 0 H∈Projection.base P:=by
  change Projection.lower E (apF 0 H)∈P
  rw[Projection.back hH]
  simpa using P.add_mem (hG' hm) (Ideal.mul_mem_right (G.A^F.totalDegree) _ hF)
 have hd:D H∈P:=by
  rw[←Projection.back hH]
  rw[he,Ideal.mem_span_singleton] at hH'
  obtain⟨U,hU⟩:=hH'
  rw[hU,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact P.add_mem (Ideal.mul_mem_right _ _ hq') (Ideal.mul_mem_left _ _ hq)
 have hv:D (H-F*G.A^F.totalDegree)∈P:=hG' (G.tangent d _ hm)
 rw[map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hv
 have ht:=P.sub_mem hd hv
 rw[sub_sub_cancel] at ht
 have hw:=P.sub_mem ht (Ideal.mul_mem_right (D (G.A^F.totalDegree)) _ hF)
 rw[add_sub_cancel_left] at hw
 exact(hp.mem_or_mem hw).resolve_left (fun e=>hu (hp.mem_of_pow_mem _ e))
theorem Bounded.acs[CharP E p](h:G.Bounded s v)(hp:P.IsPrime)
  (hG:G.eqn∈P)(hu:G.A∉P)(he:Projection.base P=Ideal.span {q})
  (hQ:abo (four s) (k*s) Q)
  (ht:af1 ((G.agt d).differential d) P n Q)(hn:n<p)
  (hd:2*(k*s)<n*q.totalDegree)
  (hf:∃I:Ideal (MvPolynomial Coord E),
   I.IsPrime∧I≤P∧G.eqn∈I∧Q∉I):
  Tangent ((G.agt d).differential d) P:=by
 apply h.extend hp hG hu he
 by_contra hq
 obtain⟨F,hF,hF',hm⟩:=h.clear hQ
 have hst:af1 ((G.agt d).differential d) P n (Projection.lower E (apF 0 F)):=by
  rw[Projection.back hF]
  have hh:=(G.tangent d).inside ((Ideal.span_singleton_le_iff_mem _).mpr hG) hm n
  apply af1.apn.mp
  simpa using (af1.ideal _ _ n).add_mem (af1.apn.mpr hh) (af1.apn.mpr (ht.mul (G.A^k)))
 have hne:apF 0 F≠0:=by
  intro hh
  obtain⟨I,hi,hle,hI,hnot⟩:=hf
  have hh':=Projection.back hF
  rw[hh,map_zero] at hh'
  have he':Ideal.span {G.eqn}≤I:=(Ideal.span_singleton_le_iff_mem _).mpr hI
  have hx:=he' hm
  rw[←hh',zero_sub,Ideal.neg_mem_iff] at hx
  exact hnot ((hi.mem_or_mem hx).resolve_right (fun e=>hu (hle (hi.mem_of_pow_mem _ e))))
 exact hd.not_ge ((repeated hp he hq hn hst hne).trans ((apH 0 F).trans hF'))
end Graph
end aaa
end
end
section
/-! The shifted determinant forces invariance on any graph surface
which exceeds the stated two-dimensional price. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:aeH E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Graph
open Projection
variable{G:Graph E}{c:ℚ}
theorem Bounded.test[CharP E p][Infinite E](h:G.Bounded s v)
  (hB:B.S=four s)(hv:B.T=three v)(hs:s≤19)
  (h₀:2000000<p)
  (hh:afQ B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j T i n)
  (hm:∀z∈T,(G.agt d).Regular d (j z))
  (hG:G.eqn∈P)(hu:G.A∉P)
  (hf:∃I:Ideal (MvPolynomial Coord E),
   I.IsPrime∧I≤P∧G.eqn∈I∧(G.agt d).check d basis ι u n r.x∉I):
  Tangent ((G.agt d).differential d) P ∧
   (G.agt d).check d basis ι u n r.x∈P:=by
 have h₁:(G.agt d).Small B.S s:=by rw[hB];exact h.agv d
 have h₂:(G.agt d).Small B.T v:=by rw[hv];exact h.index d
 have ht:=hh.avM hr hn hJ hm rfl h₁ h₂
 refine⟨?_,ht 0 Dp⟩
 have hq:=aoV hh.prime hh.dim_eq hG (by rwa[G.azb])
 let _:=hh.prime
 have hp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨q,_,he⟩:=apw hp hq
 obtain⟨hd,hx,hx',_,_,_,hg,_⟩:=hr.aay
 by_cases hdeg:2*q.totalDegree+1000≤r.graph
 · apply h.extend hh.prime hG hu he
   have hw:0<s:=(h.pos.trans_le h.wide)
   have hv':=h.pos
   have ad3:af2 B s v (Projection.lower E q) (2*q.totalDegree):=by
    have hb:(Projection.lower E q).totalDegree≤q.totalDegree:=totalDegree_rename_le _ _
    constructor
    · rw[hB]
      exact(agO (k:=s) (fun i=>by fin_cases i<;>simp[four]<;>omega) _).mono
       (Nat.mul_le_mul_right _ (by omega))
    · rw[hv]
      apply(agO (k:=2*v) (fun i=>by fin_cases i<;>simp[three]<;>omega) _).mono
      rw[←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
   have hq':Projection.lower E q∈P:=
    show q∈Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
   apply hh.contains ((aeH.aga h₁ h₂ hm).deriv ad3) (t:=1) Dp (by omega)
   intro z hz
   exact(aeH.aga h₁ h₂ hm).afs z hz _ (afF.mpr (hh.agI z hz _ hq'))
 have hy:basis.d≤r.x:=by omega
 apply h.acs hh.prime hG hu he ((h.agv d).check _ basis ι u hy hn) ht (by omega) _ hf
 have hn':r.x*r.x+2*r.x-basis.d*basis.d≤r.graph*18468:=by
  have hw:=hr.af7.2.1
  unfold aeQ.wt at hw
  exact(Nat.le_of_add_right_le hw).trans (Nat.mul_le_mul_left _ (by omega))
 have hmax:=Nat.mul_le_mul hn' hs
 omega
end Graph
end aaa
end
end
section
/-! Reconstruction for either dimension on a singular invariant
component. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
theorem afR.assemble
  (h:afR f ι u d j₀ T i₀ n)(hM:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hp:D.IsPrime)(ht:1<T.card)(hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E D)
  (htan:Tangent (M.differential d) D)
  (hsep:M.differential d M.D-M.D*M.R∈D)
  (hcheck:M.check d b ι u n r.x∈D):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),D=RingHom.ker φ ∧
   Nonempty (afV φ b ι u M d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D hp
 obtain⟨z,hz,y,hy,he⟩:=Finset.one_lt_card.mp ht
 have hD:φ M.D≠0:=by
  intro h'
  exact(hreg z hz).unit (by rw[←MvPolynomial.aeval_eq_eval];exact hs z hz _ h')
 rw[RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hsep
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD hsep
 have hm:∀a,φ (MvPolynomial.X M.value)≠af4 φ a:=by
  rw[hM]
  intro a ha
  have hx:MvPolynomial.X 0-MvPolynomial.C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr ha
  have h' (x:K) (hx':x∈T):j₀ x 0=a:=by
   have hl:=hs _ hx' _ hx
   rwa[MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
    sub_eq_zero] at hl
  exact he (h.values hz hy ((h' z hz).trans (h' y hy).symm))
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨a,ha,ha',q,hq,hq'⟩:=hδ.pair (b:=b) h.constant h.unit
  h.char h.ae6 hm (by omega:b.d<r.x) hn (RingHom.mem_ker.mp hcheck)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,a,ha,ha',q,hq,hq'⟩⟩⟩
structure afT(k:Type) [Field k] {E:Type} [Field E]
  [Algebra (Polynomial k) E](d:Derivation ℤ E E)(ι:K →+* E)
  (n:ℕ):Prop where
 inclusion:∃κ₀:K →+* k,ι=(afd E).comp κ₀
 deriv:afS k d
 char:∀i:ℕ,i+1<2130706433→(i+1:E)≠0
 length:1074472≤n
 upper:n≤2130706433
theorem ay0{c L C₀:ℚ}(hv:0<v₀)(hv':v₀≤4)
  (hl:0<L)(h₂:m=1∨m=2)
  (hC:L*((if v₀=1 then 1 else 2:ℕ):ℚ)^(m+1)≤C₀)
  (hc:95000/2*(64000/2:ℚ)^m≤c):
  ((3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ)) *
   ((7*(m+1)+1:ℕ):ℚ)^(m+1)<c*C₀*((m+1).factorial:ℚ):=by
 have h0:0≤95000/2*(64000/2:ℚ)^m:=by positivity
 apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
  (mul_le_mul hc hC (by positivity) (h0.trans hc)) (by positivity))
 rcases h₂ with rfl|rfl<;>interval_cases v₀ <;>
  norm_num[Nat.factorial]<;>linarith only[hl]
theorem ayZ(hb:afT k d ι n)
  (g:afV φ b ι (ν Polynomial.X) (G.agt d) d n r.x)
  (h:afR f ι (ν Polynomial.X) d j₀ T 2 n)
  (hreg:∀z∈T,(G.agt d).Regular d (j₀ z))
  (hr:r.Valid b.d)(hx:G.Bounded s v₀)(hv:v₀≤4)
  (hB:B₀.S=four s)(hV:B₀.T=three v₀)(ha:2*s≤B₀.a)(hb':2*v₀≤B₀.b)
  (hG:G.eqn∈RingHom.ker φ)(hG':aeU k G.law)
  (hs:∀z∈T,j₀ z∈MvPolynomial.zeroLocus E (RingHom.ker φ))
  (hcut:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→I≤RingHom.ker φ →
   G.eqn∈I→(G.agt d).check d b ι (ν Polynomial.X) n r.x∈I→dim I≤ m+1)
  (hm:dim (RingHom.ker φ)=m+1)(h₂:m=1∨m=2)
  {c:ℚ}(hc:95000/2*(64000/2:ℚ)^m≤c):
  Cap (load (RingHom.ker φ) T j₀ (fun _=>1)) (m+1)
   (c*coeff (B₀.aeX E) (RingHom.ker φ) (m+1)):=by
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,afX φ (G.agt d) g.deriv (j₀ z):=
  fun z hz=>Graph.azj g.orbit hG (hs z hz) (hreg z hz).unit
 have hn:=hb.length
 have hx':=hr.aay.2.2.1
 have hg:=g.covered (afd E) hbase h rfl hreg hseen hs hx' (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:=RingHom.ker_isPrime φ
 have hl:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hv':=hx.pos
 have ht:=hx.wide
 have hw (i:Coord) (hi:i≠0):1≤three v₀ i:=by
  fin_cases i
  · contradiction
  · exact le_rfl
  · exact(by decide:1≤2)
  · exact hv'
 have hk:=g.ay2 hbase hι hb.deriv h.ae6 hb.char hr (by omega) hb.upper
  (hx.index d) hw hx.pos hG hG' hcut hm (e:=3/2*L) (by change L<3/2*L;linarith)
  (a:=(3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m/((m+1:ℕ):ℚ))
  (by rw[mul_div_cancel₀ _ (by positivity)])
 apply hg.mass hp hm (by omega) _ hk
 · refine ay0 hx.pos hv hl h₂ ?_ hc
   refine Box.agk (by split<;>decide) ?_ ?_ hm
   · intro i
     apply le_trans _ ha
     rw[hB]
     exact Nat.mul_le_mul (by split<;>decide) (by fin_cases i<;>simp[four]<;>omega)
   · intro i
     apply le_trans _ hb'
     rw[hV]
     fin_cases i<;>simp[three]<;>split_ifs<;>omega
 intro z hz
 have hsep:MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 G.eqn)≠0:=by
  rw[G.azb];exact(hreg z hz).unit
 rcases h₂ with rfl | rfl
 · exact agC hp hm (hs z hz) hG hsep
 exact⟨0,apC (hs z hz) hG hsep⟩
end aaa
end
end
section
/-! The graph can have factors supported on the denominator locus.
One prime component contains every sample with nonzero denominator. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:aeH E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
namespace Graph
variable{G:Graph E}{R:MvPolynomial Coord E}
theorem ac2(h:active R 2):R.degreeOf 3=0:=by
 by_contra he
 have:=h 3 (mem_vars_iff_degreeOf_ne_zero.mpr he)
 contradiction
theorem ayV(G:Graph E):G.eqn.degreeOf 3≤1:=by
 apply(degreeOf_add_le 3 _ _).trans
 apply max_le
 · exact(degreeOf_mul_le ..).trans (by rw[ac2 G.lower,degreeOf_X_self])
 exact(degreeOf_mul_le ..).trans (by
  rw[ac2 (R:=G.a) (acB G.lower),ac2 G.fixed];decide)
structure Component(G:Graph E) (R:MvPolynomial Coord E):Prop where
 prime:Prime R
 factor:R∣G.eqn
 unit:G.A∉Ideal.span {R}
 minimal:∀I:Ideal (MvPolynomial Coord E),I.IsPrime→G.A∉I→G.eqn∈I→R∈I
theorem component(he:eval x G.eqn=0)(hu:eval x G.A≠0):
  ∃R,G.Component R:=by
 let P:=RingHom.ker (eval x)
 have hp:P.IsPrime:=RingHom.ker_isPrime _
 have hh:pderiv 3 G.eqn∉P:=by rw[G.azb];exact hu
 have hn:G.eqn≠0:=by intro h;exact hh (by rw[h,map_zero];exact Ideal.zero_mem _)
 obtain⟨R,hr,hr',C,hC⟩:=avA hp (show G.eqn∈P from he) hn
 have hA:G.A=R*pderiv 3 C+C*pderiv 3 R:=by
  rw[←G.azb,hC,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 have hv:pderiv 3 R≠0:=by
  intro hv
  rw[hv,mul_zero,add_zero] at hA
  exact hu (show G.A∈P from hA.symm ▸ Ideal.mul_mem_right _ _ hr)
 have hl:C.degreeOf 3=0:=by
  have hw:=G.ayV
  have hc:C≠0:=right_ne_zero_of_mul (hC ▸ hn:R*C≠0)
  have hr₀:R.degreeOf 3≠0:=mem_vars_iff_degreeOf_ne_zero.mp
   (by by_contra h;exact hv (pderiv_eq_zero_of_notMem_vars h))
  rw[hC,degreeOf_mul_eq hr'.ne_zero hc] at hw
  omega
 have hs:pderiv 3 C=0:=pderiv_eq_zero_of_notMem_vars fun h=>
  mem_vars_iff_degreeOf_ne_zero.mp h hl
 rw[hs,mul_zero,zero_add] at hA
 refine⟨R,hr',⟨C,hC⟩,fun hx=>hu (show G.A∈P from
  (Ideal.span_singleton_le_iff_mem P).mpr hr hx),?_⟩
 intro I hi hi' h
 rw[hC] at h
 exact(hi.mem_or_mem h).resolve_right (fun hc=>
  hi' (hA.symm ▸ Ideal.mul_mem_right _ _ hc))
theorem Component.agI(h:G.Component R)(he:eval x G.eqn=0)(hu:eval x G.A≠0):
  x∈zeroLocus E (Ideal.span {R}):=by
 have hr:=h.minimal _ (RingHom.ker_isPrime (eval x)) hu he
 intro p hp
 rw[aeval_eq_eval]
 exact(Ideal.span_singleton_le_iff_mem (RingHom.ker (eval x))).mpr hr hp
theorem Component.fixed(h:G.Component R)(d:Derivation ℤ E E):
  Tangent ((G.agt d).differential d) (Ideal.span {R}):=by
 have hi:=Ideal.isPrime_span_singleton_of_prime h.prime
 have hr:R∈Ideal.span {R}:=Ideal.mem_span_singleton_self _
 have he:G.eqn∈Ideal.span {R}:=Ideal.mem_span_singleton.mpr h.factor
 have ht:(G.agt d).differential d G.eqn∈Ideal.span {R}:=by
  rw[G.ayU];exact Ideal.mul_mem_left _ _ he
 obtain⟨C,hC⟩:=h.factor
 have hc:C∉Ideal.span {R}:=by
  intro hc
  apply h.unit
  rw[←G.azb,hC,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hr) (Ideal.mul_mem_right _ _ hc)
 apply Tangent.principal
 rw[hC,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at ht
 have hh:=Ideal.sub_mem _ ht (Ideal.mul_mem_right ((G.agt d).differential d C) _ hr)
 rw[add_sub_cancel_left] at hh
 exact(hi.mem_or_mem hh).resolve_left hc
end Graph
end aaa
end
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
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
 boX:af0 B l s v
 inj:Set.InjOn j (T:Set K)
 agI:∀z∈T,j z∈zeroLocus E P
 agd:¬ Cap (load P T j (fun _=>1)) 1 ((r:ℚ)/l*coeff (B.aeX E) P 1)
theorem Trace.contains(h:Trace B P T j l s v r)
  (hg:af2 B s v G k)(ht:0<t)(hk:k≤t*r)
  (hv:∀z∈T,G∈afE (j z) t):G∈P:=by
 by_contra hne
 apply h.agd
 have ha:=hg.allowed h.boX.pos h.boX.horizontal h.boX.vertical
 have hc:=ao1 (v:=fun _=>t*1) h.inj h.prime h.dim_eq hne ha
  (fun z hz=>Ideal.mem_sup_right (by simpa using hv z hz))
 rw[api (w:=fun _=>1)] at hc
 refine aoX hc ht ?_
 rw[←mul_assoc,←mul_div_assoc,←Nat.cast_mul]
 exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
  (Nat.cast_le.mpr hk) (by positivity)) (amq h.dim_eq.le)
theorem Trace.agJ(h:Trace B P T j l s v r)
  (hg:af2 B s v G k)(ht:0<t)(hk:k+n≤t*r)
  (hv:∀z∈T,G∈afE (j z) t)(hd:∀z∈T,Tangent D (afE (j z) t))
  (step:∀{a f},af2 B s v f a→af2 B s v (D f) (a+1)):
  af1 D P n G:=by
 intro i hi
 have hu:af2 B s v (D^[i] G) (k+i):=by
  clear hi
  induction i with
  | zero=>exact hg
  | succ i ih=>rw[Function.iterate_succ_apply'];exact step ih
 exact h.contains hu ht (by omega) (fun z hz=>(hd z hz).agJ (hv z hz) n i hi)
theorem Trace.avw(h:Trace B P T j l s v r)(hc:avf B D T j s v)
  (hg:G∈P)(he:G.totalDegree≤k*s)(hv:3*G.totalDegree≤k*v)
  (hn:k+n≤r):af1 D P n G:=by
 have ha:af2 B s v G k:=by
  constructor
  · rw[h.boX.first]
    exact abo.acJ he
  rw[h.boX.second]
  apply(agO (k:=3) (by intro i;omega) G).mono
  rwa[mul_comm]
 exact h.agJ ha (t:=1) (by decide) (by simpa using hn)
  (fun z hz=>afF.mpr (h.agI z hz G hg)) hc.afs hc.deriv
theorem dQq[CharP E 2130706433]
  (hi:I.IsPrime)(hd:dim I=2)(hip:I≤P)
  (hp:P.IsPrime)(he:dim P=1)(ht:Tangent D I)
  (hg:G∉I)(hs:af1 D P n G)(hn:n<2130706433)
  (hc:(G.totalDegree:ℚ)*affineDegree I<n*affineDegree P):Tangent D P:=by
 have ha:I⊔Ideal.span {G}≤af1.ideal D P n:=
  sup_le (fun _ h=>ht.inside hip h n) ((Ideal.span_singleton_le_iff_mem _).mpr hs)
 have hu:dim (I⊔Ideal.span {G})≤1:=(an4 hi hg).trans_eq (by rw[hd])
 apply Tangent.apo (B:=agv E Coord) hp hn hu ha
 refine(anY hi hd hg (show(agv E Coord).lifts G G.totalDegree
  from ⟨G,le_rfl,rfl⟩)).trans_lt ?_
 rw[avz hd,avz he] at hc
 norm_num[Nat.factorial] at hc ⊢
 linarith only[hc]
end aaa
end
end
section
section SurfaceGuardProof
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure Stable(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:aeQ)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E)(limit:ℕ:=50000):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) limit
 jets:afR f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(agF d Q).Regular d (j z)
 speed₁:(agF d Q).Small B.S s
 speed₂:(agF d Q).Small B.T v
 tangent:Tangent ((agF d Q).differential d) P
 singular:(agF d Q).check d basis ι u n r.x∈P
theorem Stable.agB{limit:ℕ}(h:Stable P T basis ι u d j n r B l s v Q limit)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤49584)(hn₀:49000≤limit):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (afV φ basis ι u (agF d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.agl.prime
 have hD:φ (agF d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[agH,map_mul])
 have hl':=h.agl.scale
 have h₀:1≤((r.c+1:ℚ)/l)*((limit:ℚ)/l):=by
  rw[div_mul_div_comm,le_div_iff₀ (by positivity),one_mul]
  have hc:=hr.aay.2.2.2.1
  exact_mod_cast (Nat.mul_le_mul ht ht).trans ((by decide:49584*49584≤95000*49000).trans
   (Nat.mul_le_mul (by omega) hn₀))
 have hm:=h.agl.agu h₀ h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end aaa
end
end SurfaceGuardProof
noncomputable section
namespace aaa
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset abk.Geometry abk.Protocol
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
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem u7W(c r l q v:ℕ)(L C₀:ℚ)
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
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) hl ht
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*v₀*L):=by
  refine g.agG hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.agl.prime h.agl.dim_eq (by decide) he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply u7W _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end aaa
end
end
section
section SurfaceSectionProof
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open Module Submodule
open scoped Classical Pointwise
variable{E L:Type} [Field E][CommRing L][IsDomain L][Algebra E L]
variable{A B D:Submodule E L}{f:L →ₐ[E] E}
theorem ifM(f:L →ₐ[E] E)[Module.Finite E A][Module.Finite E B]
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
theorem ifI(z:L)(hz:z≠0)[Module.Finite E A][Module.Finite E B]:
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
end aaa.Trace
end
end SurfaceSectionProof
noncomputable section
namespace aaa.Trace
set_option backward.isDefEq.respectTransparency false
open Module Submodule
open scoped Classical Pointwise
variable{E L:Type} [Field E][CommRing L][IsDomain L][Algebra E L]
variable{A B D:Submodule E L}{f:L →ₐ[E] E}
theorem ifF(f:L →ₐ[E] E)[Module.Finite E D]
  [Module.Finite E A][Module.Finite E B](ha:(1:L)∈A)(hb:(1:L)∈B)
  (h:∀x∈A, ∀y∈B,x*y∈D):
  finrank E A+finrank E B≤finrank E D+1:=by
 generalize hn:finrank E B=n
 induction n using Nat.strong_induction_on generalizing A B with
 | ind n ih=>
  have ht:A≤D:=fun x hx=>by simpa only[mul_one] using h x hx 1 hb
  by_cases he:∀x∈A, ∀y∈B,x*y∈A
  · rw[←hn]
    exact Nat.add_le_add (Submodule.finrank_mono ht) (ifM f ha he)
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
  have h₂:finrank E U+finrank E V=finrank E A+finrank E B:=ifI z hz'
  omega
open MvPolynomial abk.Geometry Filter
variable{σ:Type} [Finite σ]{P:Ideal (MvPolynomial σ E)}{x:σ→E}
theorem ifs(hp:P.IsPrime)(hx:x∈zeroLocus E P)(n m:ℕ):
  affineHilbertFunction P n+affineHilbertFunction P m≤affineHilbertFunction P (n+m)+1:=by
 let f:=Ideal.Quotient.liftₐ P (aeval x) (fun _ h=>hx _ h)
 have hu (q:ℕ):(1:MvPolynomial σ E ⧸ P)∈quotientDegreeLE P q:=
  mem_quotientDegreeLE.mpr ⟨1,by simp,map_one _⟩
 change finrank E (quotientDegreeLE P n)+finrank E (quotientDegreeLE P m) ≤
  finrank E (quotientDegreeLE P (n+m))+1
 apply ifF f (hu n) (hu m)
 intro a ha b hb
 obtain⟨a,ha',rfl⟩:=mem_quotientDegreeLE.mp ha
 obtain⟨b,hb',rfl⟩:=mem_quotientDegreeLE.mp hb
 rw[←map_mul]
 exact mk_mem_quotientDegreeLE ((totalDegree_mul ..).trans (Nat.add_le_add ha' hb'))
theorem dQs(hp:P.IsPrime)(hd:dim P=1)(hx:x∈zeroLocus E P)(n:ℕ):
  (affineHilbertFunction P n:ℚ)≤n*(affineHilbertPolynomial P).leadingCoeff+1:=by
 obtain⟨q,hq⟩:=eventually_atTop.mp (eventually_eval_affineHilbertPolynomial P)
 have h:(affineHilbertFunction P n:ℚ)+affineHilbertFunction P q ≤
   affineHilbertFunction P (n+q)+1:=by exact_mod_cast ifs hp hx n q
 have hd':(affineHilbertPolynomial P).natDegree=1:=hd
 have he (m:ℕ) (hm:q≤ m):
   (affineHilbertFunction P m:ℚ) =
    (affineHilbertPolynomial P).leadingCoeff*m+(affineHilbertPolynomial P).coeff 0:=by
  rw[←hq m hm,Polynomial.leadingCoeff,hd']
  conv_lhs=>rhs;rw[Polynomial.eq_X_add_C_of_natDegree_le_one hd'.le]
  simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
 rw[he q le_rfl,he (n+q) (by omega),Nat.cast_add] at h
 linarith only[h]
end aaa.Trace
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
open Module
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial (Fin 3) E)}
 {n m c:ℕ}{x:Fin 3→E}{R:MvPolynomial (Fin 3) E}
theorem hOZ(h:I≤P)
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
theorem ifm(m:ℕ):
  (((m+3).choose 3:ℕ):ℚ)=((m:ℚ)+1)*(m+2)*(m+3)/6:=by
 have h:=congrArg (fun n:ℕ=>(n:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose (m+3) 3)
 norm_num[Nat.descFactorial,Nat.factorial] at h
 linarith only[h]
theorem uE9(_hr:R≠0)(hb:n<R.totalDegree):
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
theorem hOU(hr:R≠0)(hc:(c:ℚ)≤R.totalDegree)(hc':c≤n/20):
  19*c*(n:ℚ)^2/40≤(affineHilbertFunction (Ideal.span {R}) n:ℚ):=by
 have h₁:(20:ℚ)*c≤n:=by exact_mod_cast (show 20*c≤n by omega)
 have h₀:=Nat.cast_nonneg (α:=ℚ) c
 by_cases hh:n<R.totalDegree
 · refine le_trans ?_ (Nat.cast_le.mpr (uE9 hr hh))
   rw[ifm]
   linarith only[mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n,pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
 rw[affineHilbertFunction_span_singleton hr (by omega:R.totalDegree≤n),
  Nat.card_fin,ifm,ifm,Nat.cast_sub (by omega:R.totalDegree≤n)]
 have h₂:(R.totalDegree:ℚ)≤n:=by exact_mod_cast le_of_not_gt hh
 have he:((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
   ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3):=by
  gcongr<;>first | apply mul_nonneg<;>linarith | linarith
 have ha:0≤(n:ℚ)-20*c:=by linarith
 have hn:=Nat.cast_nonneg (α:=ℚ) n
 linarith only[he,mul_nonneg (mul_nonneg h₀ hn) ha,mul_nonneg h₀ ha,
  sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]
theorem hOX(hr:R≠0)(hc:(c:ℚ)≤R.totalDegree)(hc':c≤n/4):
  c*(n:ℚ)^2/3≤(affineHilbertFunction (Ideal.span {R}) n:ℚ):=by
 have h₁:(4:ℚ)*c≤n:=by exact_mod_cast (show 4*c≤n by omega)
 have h₀:=Nat.cast_nonneg (α:=ℚ) c
 by_cases hh:n<R.totalDegree
 · refine le_trans ?_ (Nat.cast_le.mpr (uE9 hr hh))
   rw[ifm]
   linarith only[mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n,pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
 rw[affineHilbertFunction_span_singleton hr (by omega:R.totalDegree≤n),
  Nat.card_fin,ifm,ifm,Nat.cast_sub (by omega:R.totalDegree≤n)]
 have h₂:(R.totalDegree:ℚ)≤n:=by exact_mod_cast le_of_not_gt hh
 have he:((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
   ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3):=by
  gcongr<;>first | apply mul_nonneg<;>linarith | linarith
 have ha:0≤(n:ℚ)-4*c:=by linarith
 linarith only[he,mul_nonneg h₀ (sq_nonneg ((n:ℚ)-4*c)),
  mul_nonneg (sq_nonneg (c:ℚ)) ha,mul_nonneg h₀ ha,
  sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]
end aaa.Trace
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem bpu(hd:dim I=2)(hr:Prime R)
  (hm:R∈I)(hf:H∉Ideal.span {R})(hg:H∈I):
  affineDegree I≤(R.totalDegree:ℚ)*H.totalDegree:=by
 have hi:=Ideal.isPrime_span_singleton_of_prime hr
 have hi':dim (Ideal.span {R})=3:=by
  have he:=natDegree_affineHilbertPolynomial_span_singleton_add_one hr.ne_zero hi.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at he
  exact Nat.succ.inj he
 have h₁:dim (Ideal.span {R}⊔Ideal.span {H})≤2:=
  (an4 hi hf).trans_eq (by rw[hi'])
 have h₂:Ideal.span {R}⊔Ideal.span {H}≤I:=
  sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
   ((Ideal.span_singleton_le_iff_mem _).mpr hg)
 have h₃:=(aoZ (B:=agv E Coord) h₂ h₁).trans
  (anY hi hi' hf (show(agv E Coord).lifts H H.totalDegree from ⟨H,le_rfl,rfl⟩))
 rw[←affineDegree_span_singleton hr.ne_zero,avz hi',avz hd]
 norm_num[Nat.factorial] at h₃ ⊢
 linarith only[h₃]
theorem aEe{a b:ℚ}{m:ℕ}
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
theorem u7Y[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:avf B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤210)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤1610000)
  (hz:40000≤affineDegree P)(hx:affineDegree P≤8150*affineDegree I)
  (hs:96≤ s)(hv:96≤v)(hf:78750≤r):Tangent D P:=by
 have he:=Projection.aoV hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.apw hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤210*p.totalDegree:=by
  apply(bpu hd hr hm (Projection.independent hp₁ (Projection.apj _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  aEe (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.agd
  exact agq h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=dQs h.prime h.dim_eq (h.agI z hz) n
 have abw:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (hOX hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (hOU hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at abw
 norm_num[Nat.factorial] at abw
 rw[←hp'] at abw
 have hrank:=((Nat.cast_le.mpr (Projection.aoU P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt abw
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=hOZ hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have ad3:af2 B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn.trans (Nat.mul_le_mul_left k hv)
  constructor
  · rw[h.boX.first]
    exact abo.acJ (by omega)
  rw[h.boX.second]
  have hcap:abo (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   agO (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change abo Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact abo.const _
  intro i
  change abo Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact abo.var _
 have hc':af1 D P j₁ L:=h.agJ ad3 (t:=1) (by decide) (by omega)
  (fun z hz=>afF.mpr (h.agI z hz L hg)) hc.afs hc.deriv
 apply dQq hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end aaa.Trace
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G A Z₀:MvPolynomial Coord E}{i a:Coord}
 {d:Derivation ℤ E E}{n k:ℕ}
theorem u7X(hP:P.IsPrime)(hsep:pderiv 3 R∉P)
  (ht:Tangent ((agF d R).differential d) P)
  (h:active F 2)(hm:F∈P):dr d 1 (after 3) F∈P:=by
 have he:(agF d R).differential d F =
   pderiv 3 R*(Implicit.delta d (after 3) R 3 F):=by
  unfold agF aeH.differential Implicit.delta
  rw[aeJ,aeJ]
  simp only[Implicit.agt,mul_add,mul_sum,mul_assoc]
 have hu:=ht F hm
 rw[he,Implicit.agb,h.silent (by decide:(2:Coord)<3),mul_zero,sub_zero] at hu
 exact(hP.mem_or_mem ((hP.mem_or_mem hu).resolve_left hsep)).resolve_left hsep
theorem advance{w:ℕ}(hP:P.IsPrime)(hsep:pderiv 3 R∉P)
  (ht:Tangent ((agF d R).differential d) P)
  (h:Law F i n w)(hm:F∈P)(hi:pderiv i F∉P)(hle:i≤2):
  ∃g u,g∈P∧Law g 2 n u∧u-2≤w-i.val∧pderiv 2 g∉P:=by
 generalize he:2-i.val=k
 induction k using Nat.strong_induction_on generalizing i F w with
 | ind k ih=>
  by_cases hi':i=2
  · subst i;exact⟨F,w,hm,h,by omega,hi⟩
  let a:Coord:=⟨i.val+1,by omega⟩
  have ha:i.val+1=a.val:=rfl
  have hh:=u7X hP hsep ht (h.upper.weaken hle) hm
  have heq:dr d 1 (after 3) F=dr d 1 (after a) F:=by
   rw[aeJ,aeJ]
   congr 1
   refine sum_congr rfl fun m _=> ?_
   by_cases hm':m≤ i
   · simp only[after,dif_pos (show m<3 by omega),dif_pos (show m<a by omega)]
   rw[h.upper.silent (by omega:i< m),mul_zero,mul_zero]
  rw[heq] at hh
  obtain⟨g,u,hg,hl,he',hg'⟩:=ih (2-a.val) (by omega)
   (h.next (d:=d) (ae5 ha)) hh (by rwa[avD d h.upper ha]) (by omega) rfl
  exact⟨g,u,hg,hl,by omega,hg'⟩
theorem parameter[CharP E 2130706433](hp:P.IsPrime)(hs:pderiv 3 R∉P)
  (ht:Tangent ((agF d R).differential d) P)
  (hm:F∈P)(hne:F≠0)(hv:F.degreeOf 3=0)
  (hd:F.totalDegree<2130706433):
  ∃g∈P,active g 2∧pderiv 2 g∉P∧(pderiv 2 g).totalDegree≤F.totalDegree ∧
   weightedTotalDegree Fin.val (pderiv 2 g)≤weightedTotalDegree Fin.val F:=by
 have hn:=apa hp.ne_top hm hne
 let i:=F.vars.max' hn
 have hi:i∈F.vars:=max'_mem _ _
 have hl:i≤2:=by
  by_contra h
  exact mem_vars_iff_degreeOf_ne_zero.mp hi (by rw[show i=3 by omega,hv])
 have hq:Law F i F.totalDegree (weightedTotalDegree Fin.val F):=
  ⟨le_rfl,Finset.sup_le_iff.mp le_rfl,fun _ h=>le_max' _ _ h⟩
 obtain⟨f,k,b,hf,hk,hw,hfp,hk'⟩:=hq.descend hi hd hp.ne_top hm
 obtain⟨g,u,hg,hu,hl',hs'⟩:=advance hp hs ht hf hfp hk' (hk.trans hl)
 refine⟨g,hg,hu.upper,hs',(apt ..).trans ((Nat.sub_le _ _).trans hu.agv),?_⟩
 exact(Finset.sup_le_iff.mpr (hu.index.pd 2)).trans (hl'.trans (hw.trans (Nat.sub_le _ _)))
theorem pIv(ha:active A 2)(hz:active Z₀ 2)(G:MvPolynomial Coord E):
  ∃n q,active q 2∧ ∀P:Ideal (MvPolynomial Coord E),
   Z₀+MvPolynomial.X 3*A∈P→Ideal.Quotient.mk P q =
    Ideal.Quotient.mk P (G*A^n):=by
 induction G using MvPolynomial.induction_on with
 | C x=>exact⟨0,C x,by simp[active],fun _ _=>by simp⟩
 | add f g hf hg=>
  obtain⟨i,a,ha',he⟩:=hf
  obtain⟨j,b,hb',he'⟩:=hg
  refine⟨i+j,a*A^j+b*A^i,?_,fun P h=> ?_⟩
  · have hh:=aca.mpr ha
    exact aca.mp (by simpa using
     ((aca.mpr ha').mul (hh.pow j)).add ((aca.mpr hb').mul (hh.pow i)))
  rw[map_add,map_mul,map_mul _ b,he P h,he' P h]
  simp only[map_add,map_mul,map_pow,pow_add];ring
 | mul_X f i hf=>
  obtain⟨n,q,hq,he⟩:=hf
  by_cases hi:i=3
  · subst i
    refine⟨n+1,q*(-Z₀),aca.mp ((aca.mpr hq).mul (aca.mpr hz).neg),fun P h=> ?_⟩
    have hh:=Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw[map_add,map_mul,add_comm,←eq_neg_iff_add_eq_zero] at hh
    rw[map_mul,he P h,map_neg,←hh]
    simp only[pow_succ,map_mul];ring
  have hu:active (MvPolynomial.X i:MvPolynomial Coord E) 2:=by
   intro j hj
   simp only[vars_X,mem_singleton] at hj
   omega
  refine⟨n,q*MvPolynomial.X i,aca.mp ((aca.mpr hq).mul (aca.mpr hu)),fun P h=> ?_⟩
  rw[map_mul,he P h,←map_mul,mul_right_comm]
theorem transfer(hp:P.IsPrime)(hj:J.IsPrime)
  (hs:pderiv 3 R∉P)(hs':pderiv 3 R∉J)
  (ht:Tangent ((agF d R).differential d) P)
  (ht':Tangent ((agF d R).differential d) J)
  (he:Projection.base P=Projection.base J)(hf:F∈P)
  (hu:active F 2)(hv:pderiv 2 F∉P):J≤P:=by
 have iff₀ (G:MvPolynomial Coord E) (hg:active G 2):G∈P↔G∈J:=by
  conv_lhs=>rw[←Projection.back hg]
  change Projection.apF 0 G∈Projection.base P↔_
  rw[he]
  change Projection.lower E (Projection.apF 0 G)∈J↔_
  rw[Projection.back hg]
 have h:=u7X hp hs ht hu hf
 have h':=u7X hj hs' ht' hu ((iff₀ F hu).mp hf)
 rw[avC d F (by rfl:(2:Coord).val+1=(3:Coord).val)] at h h'
 intro g hg
 obtain⟨n,q,hq,he⟩:=pIv (acB (j:=2) hu) (active.aef (d:=d) hu) g
 have hjq:q∈J:=Ideal.Quotient.eq_zero_iff_mem.mp ((he J h').trans
  (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hg)))
 have hpq:=(iff₀ q hq).mpr hjq
 have hh:=Ideal.Quotient.eq_zero_iff_mem.mp ((he P h).symm.trans
  (Ideal.Quotient.eq_zero_iff_mem.mpr hpq))
 exact(hp.mem_or_mem hh).resolve_right fun e=>hv (hp.mem_of_pow_mem _ e)
end aaa.Trace
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open Polynomial
open scoped Classical
variable{E R:Type} [Field E][CommRing R][Nontrivial R][Algebra E R]{S:Subalgebra E R}
 {P:Ideal R}{x:R}{A B:Derivation ℤ R R}
private theorem u7P{L:Type} [CommRing L][Nontrivial L]{p q:Polynomial L}{n:ℕ}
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
private theorem u7R{L:Type} [CommRing L][Nontrivial L]{p q:Polynomial L}
  (h:p.natDegree≤q.natDegree)(hn:0<q.natDegree):
  (C p.leadingCoeff*q-C q.leadingCoeff*(p*Polynomial.X^(q.natDegree-p.natDegree))).natDegree <
   q.natDegree:=by
 apply u7P hn (natDegree_C_mul_le _ _)
  ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_))
 · rw[coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (by omega),
    Nat.sub_sub_self h,coeff_natDegree,coeff_natDegree,mul_comm]
 rw[natDegree_X_pow];omega
private theorem u7Q{L:Type} [CommRing L][Nontrivial L]{p:Polynomial L}
  (hn:0<p.natDegree):(p-C p.leadingCoeff*Polynomial.X^p.natDegree).natDegree<p.natDegree:=by
 apply u7P hn le_rfl ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le)
 rw[coeff_C_mul,coeff_X_pow_self,mul_one,coeff_natDegree]
theorem u7S(hp:P.IsPrime)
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
      have hdeg:f'.natDegree<f.natDegree:=u7Q (by omega)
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
     exact u7R hle (by omega)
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
end aaa.Trace
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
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
theorem dQi (hp:P.IsPrime)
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
 have hu:=u7S hp ha hw p q hfp hgp
 have hh:=Ideal.add_mem _ hu (Ideal.mul_mem_left _ (A (Polynomial.aeval (MvPolynomial.X i) q)) hfd)
 rw[sub_add_cancel] at hh
 exact(hp.mem_or_mem hh).resolve_left hfa
theorem dP5 (hp:P.IsPrime) {x y:Coord→E} (hx:x∈zeroLocus E P)
  (hy:y∈zeroLocus E P) (hne:x 0≠y 0)
  (h:G∈supported E {0}) (hg:G∈P):G=0:=by
 have h₀:MvPolynomial.X 0-MvPolynomial.C (x 0)∉P:=by
  intro hm
  have hh:=hy _ hm
  rw[map_sub,aeval_X,aeval_C,sub_eq_zero] at hh
  exact hne hh.symm
 have he:∀i∈G.vars,i=0:=fun _ hi=>mem_supported.mp h hi
 rw[←ao6 he] at hg ⊢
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
end aaa.Trace
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E} {s v l r:ℕ} {i:Coord} {w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord} {j:K→ Coord→E} {T:Finset K}
theorem dQl (hp:P.IsPrime) (hd:dim P=1) {x:Coord→E} (hx:x∈zeroLocus E P)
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
  have he:=dQs hp hd hx 80000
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
theorem dQn [CharP E 2130706433] (hp:P.IsPrime)
  {x y:Coord→E} (hx:x∈zeroLocus E P) (hy:y∈zeroLocus E P)
  (hne:x 0≠y 0) (h:G∈supported E {i,0}) (hg:G∈P)
  (h₀:G≠0) (hd:G.totalDegree≤80000):
  ∃F∈P,F∈supported E {i,0}∧F.totalDegree≤80000∧pderiv i F∉P:=by
 induction G using WellFounded.induction (measure totalDegree).wf with
 | h G ih=>
  by_cases hv:i∈G.vars
  · by_cases hl:pderiv i G∈P
    · have hne':=aoT (show G.totalDegree<2130706433 by omega) hv
      have hl':pderiv i G∈supported E {i,0}:=
       mem_supported.mpr (fun _ hu=>mem_supported.mp h (lH9 hu))
      have ht:0<G.totalDegree:=(Nat.pos_of_ne_zero
       (mem_vars_iff_degreeOf_ne_zero.mp hv)).trans_le (degreeOf_le_totalDegree ..)
      have he:=apt G i
      exact ih _ (show(pderiv i G).totalDegree<G.totalDegree by omega)
       hl' hl hne' (by omega)
    exact⟨G,hg,h,hd,hl⟩
  apply(h₀ (dP5 hp hx hy hne (mem_supported.mpr ?_) hg)).elim
  intro k hk
  rcases mem_supported.mp h hk with rfl|hh
  · exact(hv hk).elim
  exact hh
theorem u7Z [CharP E 2130706433] (h:Trace B P T j l s v r)
  (hc:avf B D T j s v) (hz:affineDegree P≤40000)
  (hs:96≤ s) (hv:96≤v) (hf:78750≤r) (hl:l≤r)
  (hj:Set.InjOn (fun z=>j z 0) (T:Set K)):Tangent D P:=by
 have hmany:1<T.card:=by
  by_contra! h'
  apply h.agd
  have he:1≤(r:ℚ)/l:=by
   rw[le_div_iff₀ (by exact_mod_cast h.boX.pos),one_mul]
   exact_mod_cast hl
  exact agq h.dim_eq ((show(T.card:ℚ)≤1 by exact_mod_cast h').trans he)
 obtain⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp hmany
 have hm:j x 0≠j y 0:=fun he=>hne (hj hx hy he)
 have hu:∀w:Finset Coord, ∀g∈supported E (insert 0 (w:Set Coord)),g∈P→D g∈P:=by
  intro w
  induction w using Finset.induction_on with
  | empty=>
   intro g hg hgp
   rw[Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord)={0} by ext;simp] at hg
   rw[dP5 h.prime (h.agI _ hx) (h.agI _ hy) hm hg hgp,map_zero]
   exact Ideal.zero_mem _
  | @insert i w hi ih=>
   rw[coe_insert,Set.insert_comm]
   by_cases hed:i=0
   · subst i
     simpa using ih
   let u:=insert (0:Coord) (w:Set Coord)
   have hw₀:(0:Coord)∈u:=Set.mem_insert _ _
   have hi':i∉u:=by simp[u,hi,hed]
   obtain⟨g,hg,hwg,hg₀,hdg⟩:=dQl h.prime h.dim_eq (h.agI _ hx) hz hed
   obtain⟨f,hf',hfw,hfd,hfp⟩:=
    dQn h.prime (h.agI _ hx) (h.agI _ hy) hm hwg hg hg₀ hdg
   have hd:=h.avw hc hf' (k:=2500) (n:=2) (by omega) (by omega) (by omega)
   have hh:f∈supported E (insert i u):=
    supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
   exact dQi h.prime ih hi' hh hf' hfp (hd 1 (by decide))
 intro g hg
 exact hu univ g (mem_supported.mpr (by simp)) hg
end aaa.Trace
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem pID(hd:dim I=2)(hr:Prime R)
  (hm:R∈I)(hf:H∉Ideal.span {R})(hg:H∈I):
  affineDegree I≤(R.totalDegree:ℚ)*H.totalDegree:=by
 have hi:=Ideal.isPrime_span_singleton_of_prime hr
 have hi':dim (Ideal.span {R})=3:=by
  have he:=natDegree_affineHilbertPolynomial_span_singleton_add_one hr.ne_zero hi.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at he
  exact Nat.succ.inj he
 have h₁:dim (Ideal.span {R}⊔Ideal.span {H})≤2:=
  (an4 hi hf).trans_eq (by rw[hi'])
 have h₂:Ideal.span {R}⊔Ideal.span {H}≤I:=
  sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
   ((Ideal.span_singleton_le_iff_mem _).mpr hg)
 have h₃:=(aoZ (B:=agv E Coord) h₂ h₁).trans
  (anY hi hi' hf (show(agv E Coord).lifts H H.totalDegree from ⟨H,le_rfl,rfl⟩))
 rw[←affineDegree_span_singleton hr.ne_zero,avz hi',avz hd]
 norm_num[Nat.factorial] at h₃ ⊢
 linarith only[h₃]
theorem pIC{R:MvPolynomial (Fin 3) E}{n c:ℕ}(hr:R≠0)(hc:(c:ℚ)≤R.totalDegree)(hc':c≤n/100):
  99*c*(n:ℚ)^2/200≤(affineHilbertFunction (Ideal.span {R}) n:ℚ):=by
 have h₁:(100:ℚ)*c≤n:=by exact_mod_cast (show 100*c≤n by omega)
 have h₀:=Nat.cast_nonneg (α:=ℚ) c
 by_cases hh:n<R.totalDegree
 · refine le_trans ?_ (Nat.cast_le.mpr (uE9 hr hh))
   rw[ifm]
   linarith only[mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n,pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
 rw[affineHilbertFunction_span_singleton hr (by omega:R.totalDegree≤n),
  Nat.card_fin,ifm,ifm,Nat.cast_sub (by omega:R.totalDegree≤n)]
 have h₂:(R.totalDegree:ℚ)≤n:=by exact_mod_cast le_of_not_gt hh
 have he:((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
   ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3):=by
  gcongr<;>first | apply mul_nonneg<;>linarith | linarith
 have ha:0≤(n:ℚ)-100*c:=by linarith
 have hn:=Nat.cast_nonneg (α:=ℚ) n
 linarith only[he,mul_nonneg (mul_nonneg h₀ hn) ha,mul_nonneg h₀ ha,
  sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]
def tSF(v r:ℕ)(a b:ℚ):Prop:=
  (181≤v∧77250≤r∧b≤13180*a) ∨
  (175≤v∧77330≤r∧b≤12780*a) ∨
  (165≤v∧77540≤r∧b≤11720*a) ∨
  (97≤v∧79570≤r∧b≤6870*a) ∨
  (55≤v∧77750≤r∧b≤3940*a) ∨
  (25≤v∧90320≤r∧b≤2100*a)
theorem tSI{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤1982000)(hm:a≤247*m)
  (hb:40000≤b)(hx:tSF v r a b):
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
theorem uE6[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:avf B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤247)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤1982000)
  (hz:40000≤affineDegree P)(hx:tSF v r (affineDegree I) (affineDegree P))
  (hs:v≤ s):Tangent D P:=by
 have he:=Projection.aoV hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.apw hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤247*p.totalDegree:=by
  apply(pID hd hr hm (Projection.independent hp₁ (Projection.apj _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  tSI (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.agd
  exact agq h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=dQs h.prime h.dim_eq (h.agI z hz) n
 have abw:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (hOX hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (pIC hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at abw
 norm_num[Nat.factorial] at abw
 rw[←hp'] at abw
 have hrank:=((Nat.cast_le.mpr (Projection.aoU P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt abw
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=hOZ hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have ad3:af2 B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn
  constructor
  · rw[h.boX.first]
    exact abo.acJ (by omega)
  rw[h.boX.second]
  have hcap:abo (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   agO (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change abo Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact abo.const _
  intro i
  change abo Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact abo.var _
 have hc':af1 D P j₁ L:=h.agJ ad3 (t:=1) (by decide) (by omega)
  (fun z hz=>afF.mpr (h.agI z hz L hg)) hc.afs hc.deriv
 apply dQq hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end aaa.Trace
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E} {s v l r:ℕ} {i:Coord} {w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord} {j:K→ Coord→E} {T:Finset K}
theorem pIE [CharP E 2130706433] (h:Trace B P T j l s v r)
  (hc:avf B D T j s v) (hz:affineDegree P≤40000)
  (hs:25≤ s) (hv:25≤v) (hf:77250≤r) (hl:l≤r)
  (hj:Set.InjOn (fun z=>j z 0) (T:Set K)):Tangent D P:=by
 have hmany:1<T.card:=by
  by_contra! h'
  apply h.agd
  have he:1≤(r:ℚ)/l:=by
   rw[le_div_iff₀ (by exact_mod_cast h.boX.pos),one_mul]
   exact_mod_cast hl
  exact agq h.dim_eq ((show(T.card:ℚ)≤1 by exact_mod_cast h').trans he)
 obtain⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp hmany
 have hm:j x 0≠j y 0:=fun he=>hne (hj hx hy he)
 have hu:∀w:Finset Coord, ∀g∈supported E (insert 0 (w:Set Coord)),g∈P→D g∈P:=by
  intro w
  induction w using Finset.induction_on with
  | empty=>
   intro g hg hgp
   rw[Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord)={0} by ext;simp] at hg
   rw[dP5 h.prime (h.agI _ hx) (h.agI _ hy) hm hg hgp,map_zero]
   exact Ideal.zero_mem _
  | @insert i w hi ih=>
   rw[coe_insert,Set.insert_comm]
   by_cases hed:i=0
   · subst i
     simpa using ih
   let u:=insert (0:Coord) (w:Set Coord)
   have hw₀:(0:Coord)∈u:=Set.mem_insert _ _
   have hi':i∉u:=by simp[u,hi,hed]
   obtain⟨g,hg,hwg,hg₀,hdg⟩:=dQl h.prime h.dim_eq (h.agI _ hx) hz hed
   obtain⟨f,hf',hfw,hfd,hfp⟩:=
    dQn h.prime (h.agI _ hx) (h.agI _ hy) hm hwg hg hg₀ hdg
   have hd:=h.avw hc hf' (k:=9600) (n:=2) (by omega) (by omega) (by omega)
   have hh:f∈supported E (insert i u):=
    supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
   exact dQi h.prime ih hi' hh hf' hfp (hd 1 (by decide))
 intro g hg
 exact hu univ g (mem_supported.mpr (by simp)) hg
end aaa.Trace
end
end
