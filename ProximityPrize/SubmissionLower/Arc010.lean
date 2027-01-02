-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc009
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
/-! Finite exceptional sets do not affect coefficient extraction over an infinite field. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
theorem avQ(ρ:E →+* F)(u:Fin k→E)(h:A.natDegree<k):
  (vandermonde u).map ρ *ᵥ toFn k A=fun i=>eval (ρ (u i)) A:=by
 funext i
 have he:=ako (leval (ρ (u i))) 1 (toFn k A)
 rw[ofFn_comp_toFn_eq_id_of_natDegree_lt h,one_mul] at he
 refine Eq.trans ?_ he
 unfold mulVec dotProduct
 refine sum_congr rfl fun j _=> ?_
 change ρ (u i^j.val)*_=eval _ _*_
 rw[one_mul,eval_X_pow,map_pow]
theorem ajh.avp[Infinite E](hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (S:Set E)(hS:S.Finite)(v:F)(w:σ→ℕ)(m:ℕ)
  (h:∀z∉S,ajh φ w m (v*eval (ρ z) A))(l:ℕ):
  ajh φ w m (v*A.coeff l):=by
 let k:=A.natDegree+1
 let e:=hS.infinite_compl.natEmbedding _
 let u:=fun i:Fin k=>(e i.val).val
 have hu:Function.Injective u:=
  fun _ _ h=>Fin.ext (e.injective (Subtype.ext h))
 have hv:=nonsing_inv_mul (vandermonde u)
  (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu))
 have hI:=congrArg (fun M:Matrix (Fin k) (Fin k) E=>M.map ρ) hv
 rw[Matrix.map_mul,Matrix.map_one] at hI<;>try simp
 have he:((vandermonde u)⁻¹).map ρ *ᵥ (fun i=>eval (ρ (u i)) A)=toFn k A:=by
  rw[←avQ ρ u (show A.natDegree<k from Nat.lt_succ_self _),
   mulVec_mulVec,hI,one_mulVec]
 by_cases hl:l<k
 · change ajh φ w m (v*toFn k A ⟨l,hl⟩)
   rw[←he,mulVec,dotProduct,mul_sum]
   refine ajh.sum fun i _=> ?_
   rw[Matrix.map_apply,mul_left_comm]
   exact(h (u i) (e i.val).property).alo hc _
 rw[coeff_eq_zero_of_natDegree_lt (by unfold k at hl;omega),mul_zero]
 exact ajh.zero
end aaa
end
end
section
/-! Independent extraction across all columns gives one multiplier for all degree-k products. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
theorem ajh.avB[Infinite E](hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (p:Fin k→ Polynomial F)(v:F)
  (h:∀u:Fin k→E,Function.Injective u →
   ajh φ w m (v * ∏i,eval (ρ (u i)) (p i))) (l:Fin k→ℕ):
  ajh φ w m (v * ∏i,(p i).coeff (l i)):=by
 let g:=fun (s:Finset (Fin k)) (u:Fin k→E) (i:Fin k)=>
  if i∈s then (p i).coeff (l i) else eval (ρ (u i)) (p i)
 have hS (s:Finset (Fin k)) (u:Fin k→E) (hu:∀i∉s, ∀j∉s,u i=u j→i=j):
   ajh φ w m (v * ∏i,g s u i):=by
  induction s using Finset.induction_on generalizing u with
  | empty=>
   simpa[g] using h u (fun i j hh=>hu i (by simp) j (by simp) hh)
  | @insert i s hi ih=>
   rw[←prod_erase_mul _ _ (mem_univ i),←mul_assoc,show g (insert i s) u i=_ from
    if_pos (mem_insert_self i s)]
   refine ajh.avp hc (Set.range u) (Set.finite_range _) _ _ _ ?_ _
   intro z hz
   let u':=Function.update u i z
   have hu':∀a∉s, ∀b∉s,u' a=u' b→a=b:=by
    intro a ha b hb he
    by_cases ha':a=i
    · subst a
      by_contra hb'
      simp only[u',Function.update_self,Function.update_of_ne (Ne.symm hb')] at he
      exact hz ⟨b,he.symm⟩
    by_cases hb':b=i
    · subst b
      simp only[u',Function.update_self,Function.update_of_ne ha'] at he
      exact(hz ⟨a,he⟩).elim
    apply hu a (by simp[ha,ha']) b (by simp[hb,hb'])
    simpa[u',ha',hb'] using he
   have hv:=ih u' hu'
   have he:(∏j∈univ.erase i,g s u' j) =
     ∏j∈univ.erase i,g (insert i s) u j:=by
    apply prod_congr rfl
    intro j hj
    simp[g,u',(mem_erase.mp hj).1]
   rw[←prod_erase_mul _ _ (mem_univ i),he,←mul_assoc] at hv
   simpa only[g,u',if_neg hi,Function.update_self] using hv
 simpa[g] using hS univ (fun _=>0) (by simp)
theorem Common.block[Infinite E](H:Common φ ρ e D P Q A B)
  (h:ajS w c s n P Q)(hD:abo w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n):
  ∃v:F,v≠0∧ ∀(y:Fin k→Bool) (l:Fin k→ℕ),
   ajh φ w (alZ d x k (x+d)*c+m*s)
    (v * ∏i,(if y i then A else B).coeff (l i)):=by
 refine⟨(((φ D)^aj3 a b)⁻¹*(φ D)^alX (x+d) k*H.c),
  mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
   (pow_ne_zero _ H.unit)) H.ne,fun y l=> ?_⟩
 exact ajh.avB H.coeff (fun i=>if y i then A else B) _
  (fun u hu=>H.at2 h hD ha hb hm hd hn u hu y) l
end aaa
end
end
section
/-! Effective tests for invariance of a surface on a regular branch. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem af1.divide{R:Type} [CommRing R]{P:Ideal R}{D:Derivation ℤ R R}
  {f g:R}(hp:P.IsPrime)(h:af1 D P n (f*g))(hg:g∉P):
  af1 D P n f:=by
 intro i hi
 induction i using Nat.strong_induction_on with
 | ind i ih=>
  have hh:af1 D P i f:=fun j hj=>ih j hj (hj.trans hi)
  have h₁:=P.sub_mem (h i hi) (hh.leading g)
  rw[sub_sub_cancel] at h₁
  exact(hp.mem_or_mem h₁).resolve_right hg
open UniqueFactorizationMonoid in
theorem avA{R:Type} [CommRing R][UniqueFactorizationMonoid R]
  {P:Ideal R}(hp:P.IsPrime){f:R}(hf:f∈P)(hne:f≠0):
  ∃g∈P,Prime g∧g∣f:=by
 have ha:(factors f).prod∈P:=by
  obtain⟨u:Rˣ,hu:(factors f).prod*u=f⟩:=factors_prod hne
  rwa[←hu,Ideal.mul_unit_mem_iff_mem _ u.isUnit] at hf
 obtain⟨q,h₁,h₂⟩:=(hp.multiset_prod_mem_iff_exists_mem _).mp ha
 exact⟨q,h₂,prime_of_factor _ h₁,dvd_of_mem_factors h₁⟩
theorem avH(hp:P.IsPrime)(h:H∈P)
  (h':pderiv 3 H∉P)(he:af1 D P n H):
  ∃Q∈P,Prime Q∧Q∣H∧pderiv 3 Q∉P∧af1 D P n Q:=by
 have hz:H≠0:=by rintro rfl;exact h' (by simp)
 obtain⟨Q,hQ,hq,g,rfl⟩:=avA hp h hz
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h'
 have he':g*pderiv 3 Q∉P:=fun hm=>h' (P.add_mem (Ideal.mul_mem_right _ _ hQ) hm)
 exact⟨Q,hQ,hq,dvd_mul_right _ _,fun hm=>he' (Ideal.mul_mem_left _ _ hm),
  af1.divide hp he (fun hg=>he' (Ideal.mul_mem_right _ _ hg))⟩
def agv(E σ:Type)[Field E]:Embedding E σ σ where
 afH:=AlgHom.id _ _
 anp:=id
 unit:=fun _=>rfl
theorem avz{σ:Type} [Finite σ]{I:Ideal (MvPolynomial σ E)}
  (hd:dim I=n):
  affineDegree I=n.factorial*coeff (agv E σ) I n:=by
 have h:(agv E σ).pull I=I:=rfl
 rw[affineDegree,Polynomial.leadingCoeff,
  show(affineHilbertPolynomial I).natDegree=n from hd,coeff,h]
theorem Tangent.test[CharP E p](hp:P.IsPrime)(hd:dim P=2)
  (hq:Prime Q)(hf:F∉Ideal.span {Q})
  (h₁:af1 D P n Q)(h₂:af1 D P n F)
  (hn:n<p)(hc:(Q.totalDegree:ℚ)*F.totalDegree<n*affineDegree P):
  Tangent D P:=by
 let I:=Ideal.span {Q}
 have hI:=Ideal.isPrime_span_singleton_of_prime hq
 have hi:dim I=3:=by
  have he:=natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hI.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at he
  exact Nat.succ.inj he
 have he:dim (I⊔Ideal.span {F})≤2:=(an4 hI hf).trans_eq (by rw[hi])
 have h:=anY (B:=agv E Coord) hI hi hf
  (show(agv E Coord).lifts F F.totalDegree from ⟨F,le_rfl,rfl⟩)
 have he':I⊔Ideal.span {F}≤af1.ideal D P n:=
  sup_le ((Ideal.span_singleton_le_iff_mem _).mpr h₁) ((Ideal.span_singleton_le_iff_mem _).mpr h₂)
 apply Tangent.apo (B:=agv E Coord) hp hn he he'
 apply lt_of_le_of_lt h
 rw[←affineDegree_span_singleton hq.ne_zero,avz hi,avz hd] at hc
 norm_num[Nat.factorial] at hc ⊢
 linarith only[hc]
end aaa
end
end
section
/-! Keeping a transverse derivative at any prescribed order near each
sample point. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace Tangent
section
variable{R:Type} [CommRing R]{δ:Derivation ℤ R R}{I J:Ideal R}
theorem avx(h:Tangent δ I)(h':Tangent δ J):Tangent δ (I*J):=by
 intro x hx
 refine Submodule.mul_induction_on hx (fun a ha b hb=> ?_) (fun a b ha hb=> ?_)
 · rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]
   exact(I*J).add_mem (Ideal.mul_mem_mul ha (h' _ hb)) (Ideal.mul_mem_mul (h _ ha) hb)
 rw[map_add]
 exact(I*J).add_mem ha hb
theorem power(h:Tangent δ I)(n:ℕ):Tangent δ (I^n):=by
 induction n with
 | zero=>intro _ _;simp
 | succ n ih=>rw[pow_succ];exact ih.avx h
theorem principal{Q:R}(h:δ Q∈Ideal.span {Q}):Tangent δ (Ideal.span {Q}):=by
 intro f hf
 obtain⟨g,rfl⟩:=Ideal.mem_span_singleton.mp hf
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self Q))
  (Ideal.mul_mem_left _ _ h)
theorem inside(h:Tangent δ I)(hI:I≤J){f:R}(hf:f∈I)(n:ℕ):
  af1 δ J n f:=fun i hi=>hI (h.agJ hf n i hi)
end
theorem agM{σ:Type} [Fintype σ]{d:Derivation ℤ E E}
  {x:σ→E}{V:σ→MvPolynomial σ E}{A:MvPolynomial σ E}
  (hv:∀i,eval x (V i)=eval x A*d (x i))(n:ℕ):
  Tangent (dr d A V) (afE x n):=by
 rw[anC]
 apply Tangent.power
 intro Q hQ
 rw[afF,aeval_eq_eval] at hQ ⊢
 rw[agc _ _ _ _ hv,hQ,map_zero,mul_zero]
theorem low[CharP E p][Infinite E](hp:P.IsPrime)(hd:dim P=2)
  (hq:Prime Q)(h:Q∈P)(h':pderiv 3 Q∉P)
  (h₁:af1 D P n Q)(hn:n<p)(hl:Q.totalDegree<n)
  (h₂:∀F∈P,(F.totalDegree:ℚ)≤affineDegree P→af1 D P n F):
  Tangent D P:=by
 obtain⟨F,hf,hf₀,hf₁,hf₂⟩:=Projection.apy hp hd h h'
 have hq':=Projection.independent hf₀ hf₁
  (show pderiv 3 Q≠0 by rintro he;exact h' (he.symm ▸ P.zero_mem))
 refine Tangent.test hp hd hq hq' h₁ (h₂ F hf hf₂) hn ?_
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf₂ (by positivity))
  (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hl) (affineDegree_pos hp.ne_top))
end Tangent
end aaa
end
end
section
/-! Heavy surfaces force differential invariance. Costs are recorded
in units of the two speed caps s and v, with l units to an affine tile. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ J:Type} [Field E][Fintype σ]{s v l k n p t:ℕ}
 {P:Ideal (MvPolynomial σ E)}{H F g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{B:Box σ}{c:ℚ}{r:ℕ}
 {D:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}
structure af2(B:Box σ) (s v:ℕ) (g:MvPolynomial σ E) (k:ℕ):Prop where
 first:abo B.S (k*s) g
 second:abo B.T (k*v) g
omit [Fintype σ] in
theorem af2.mono(h:af2 B s v g k)(hn:k≤n):af2 B s v g n:=
 ⟨h.first.mono (Nat.mul_le_mul_right _ hn),h.second.mono (Nat.mul_le_mul_right _ hn)⟩
theorem af2.allowed(h:af2 B s v g k)(hl:0<l)
  (ha:l*s≤B.a)(hb:l*v≤B.b):
  anJ (B.aeX E) g ((k:ℚ)/l):=
 ⟨l,k,hl,B.power h.first h.second ha hb,by rw[mul_div_cancel₀ _ (by positivity)]⟩
theorem agO{W:σ→ℕ}(hw:∀i,W i≤k)(g:MvPolynomial σ E):
  abo W (g.totalDegree*k) g:=by
 have he:=(abo.acJ (le_refl g.totalDegree)).scale k
 rw[mul_comm]
 exact he.avs W (by simpa using hw)
structure afQ(B:Box σ) (P:Ideal (MvPolynomial σ E)) (T:Finset J) (u:J→σ→E)
  (s v l:ℕ)(c:ℚ)(r:ℕ):Prop where
 prime:P.IsPrime
 dim_eq:dim P=2
 agI:∀z∈T,u z∈zeroLocus E P
 scale:0<l
 left:l*s≤B.a
 right:l*v≤B.b
 pos:0≤c
 avr:aeR (B.aeX E) P T u (fun _=>1) 1 c
 agd:¬ Cap (load P T u (fun _=>1)) 2
  (c*((r:ℚ)/l)*coeff (B.aeX E) P 2)
namespace afQ
variable(h:afQ B P T u s v l c r)
include h
theorem contains(hg:af2 B s v g k)
  (ht:0<t)(hk:k≤t*r)(hv:∀z∈T,g∈afE (u z) t):
  g∈P:=by
 by_contra hm
 apply h.agd
 refine h.avr.uniform (d:=2) h.pos Dp le_rfl h.prime h.dim_eq hm
  (hg.allowed h.scale h.left h.right) (fun z hz=>Ideal.mem_sup_right (hv z hz)) ht ?_
 rw[mul_left_comm (t:ℚ) c,←mul_div_assoc (t:ℚ),←Nat.cast_mul]
 exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk)
  (by positivity)) h.pos
theorem agJ(hg:af2 B s v g k)
  (ht:0<t)(hk:k+n≤t*r)(hv:∀z∈T,g∈afE (u z) t)
  (hd:∀z∈T,Tangent D (afE (u z) t))
  (hstep:∀{a f},af2 B s v f a→af2 B s v (D f) (a+1)):
  af1 D P n g:=by
 intro i hi
 have hi':af2 B s v (D^[i] g) (k+i):=by
  clear hi
  induction i with
  | zero=>exact hg
  | succ i ih=>rw[Function.iterate_succ_apply'];exact hstep ih
 exact h.contains hi' ht (by omega) (fun z hz=>(hd z hz).agJ (hv z hz) n i hi)
end afQ
end aaa
end
end
section
/-! Uniform invariance threshold for the scalar chart. For small ordinary
degree a projected equation is used. At larger degree the independent
short interpolation equation leaves at most 18700 relevant derivatives. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{B:Box Coord}{s v l r:ℕ}{c:ℚ}{J:Type}
 {T:Finset J}{u:J→ Coord→E}
structure avf(B:Box Coord) (D:Derivation ℤ (MvPolynomial Coord E)
  (MvPolynomial Coord E))(T:Finset J)(u:J→ Coord→E)(s v:ℕ):Prop where
 deriv:∀{a f},af2 B s v f a→af2 B s v (D f) (a+1)
 afs:∀z∈T,Tangent D (afE (u z) 1)
theorem af0.avy(h:af0 B l s v)(F:MvPolynomial Coord E):
  af2 B s v F (3*F.totalDegree):=by
 have hs:=h.agv
 have hv:=h.index
 constructor
 · rw[h.first,mul_comm 3,mul_assoc]
   exact agO (by intro i;omega) _
 rw[h.second,mul_comm 3,mul_assoc]
 exact agO (by intro i;omega) _
theorem afQ.avw(h:afQ B P T u s v l c r)(hs:af0 B l s v)
  (hc:avf B D T u s v)(hf:∀z∈T,eval (u z) F=0)
  (hn:3*F.totalDegree+n≤r):af1 D P n F:=by
 exact h.agJ (hs.avy F) (t:=1) Dp (by simpa using hn)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact hf z hz))
  hc.afs hc.deriv
theorem afQ.avL[CharP E p][Infinite E]
  (h:afQ B P T u s v l c r)(hs:af0 B l s v)(hc:avf B D T u s v)
  (hp:18700<p)(hr:49584≤r)
  (hH:H∈P)(hH':pderiv 3 H∉P)(hb:H.totalDegree≤251)
  (hD:D H∈Ideal.span {H})
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (u z) F=0):
  Tangent D P:=by
 have ht:=(Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
  (Ideal.mem_span_singleton_self H) 18700
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=avH h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤107
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤107:=by exact_mod_cast hf'.trans he
   exact h.avw hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.avw hs hc hfv (n:=18700) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤251:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7652:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
end aaa
end
end
section
/-! Restoring the last jet after descending through a singular leading
coefficient. Each prolongation either gives a cheap proper cut or replaces
the equation with one that is linear in the next derivative. -/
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
inductive Derived(d:Derivation ℤ E E) (H:MvPolynomial Coord E):
  MvPolynomial Coord E→ Prop
 | base:Derived d H H
 | pd {F} (h:Derived d H F) (a:Coord):Derived d H (pderiv a F)
 | up {F} (h:Derived d H F) (a:Coord):Derived d H (dr d 1 (after a) F)
variable{a:Coord}
theorem ae5(h:i.val+1=a.val):i<a:=by omega
theorem active.weaken(h:active Q i)(ha:i≤a):active Q a:=
 fun _ hj=>(h _ hj).trans ha
theorem active.aef(h:active Q i):active (dr d 1 (after i) Q) i:=
 aca.mp (adX d _ _ abo.one (aop i) (aca.mpr h))
theorem active.silent(h:active Q i)(ha:i<a):pderiv a Q=0:=
 pderiv_eq_zero_of_notMem_vars fun hv=>(h _ hv).not_gt ha
theorem aeL(h:i.val+1=a.val)(k:Coord):
  (after a k:MvPolynomial Coord E) =
   after i k+if k=i then MvPolynomial.X a else 0:=by
 by_cases hk:k=i
 · subst k
   have h':(⟨i.val+1,by omega⟩:Coord)=a:=Fin.ext h
   simp[after,ae5 h,h']
 unfold after
 rw[ite_eq_right hk,add_zero]
 split_ifs<;>first | rfl | omega
theorem avC(d:Derivation ℤ E E)(Q:MvPolynomial Coord E)
  (h:i.val+1=a.val):
  dr d 1 (after a) Q=dr d 1 (after i) Q+MvPolynomial.X a*pderiv i Q:=by
 rw[aeJ,aeJ]
 simp only[aeL h,add_mul,ite_mul,zero_mul,sum_add_distrib,
  sum_ite_eq',mem_univ,ite_true,add_assoc]
theorem avD(d:Derivation ℤ E E)(h:active Q i)(ha:i.val+1=a.val):
  pderiv a (dr d 1 (after a) Q)=pderiv i Q:=by
 have h₁:=(active.aef (d:=d) h).silent (ae5 ha)
 have h₂:=(acB (j:=i) h).silent (ae5 ha)
 rw[avC _ _ ha,map_add,h₁,Derivation.leibniz,h₂]
 simp[pderiv_X]
theorem avE(h:active Q i)(ha:i<a)(hx:Aligned d x a)
  (hQ:eval x Q=0):eval x (dr d 1 (after a) Q)=0:=by
 have hh:=h.weaken ha.le
 have he:=Implicit.correction d (after a) Q a (an8 a x) hx.trimmed
  ((aoh (aca.mpr hh) x).trans hQ)
 rw[aoh (aca.mpr hh.aef),h.silent ha,map_zero,mul_zero] at he
 exact he
theorem Law.next(h:Law Q i b w)(ha:i<a):
  Law (dr d 1 (after a) Q) a b (w+1):=
 ⟨acP (adX _ _ _ abo.one (adL a)
  (abo.acJ h.agv)),
  adX _ _ _ (abo.one.mono Dp) (adK a) h.index,
  (h.upper.weaken ha.le).aef⟩
end aaa
end
end
section
/-! Reaching a law with nonvanishing separant for every heavy surface
over the original equation. -/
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
variable{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
theorem Law.trace[CharP E p](h:Law Q i b w)(hi:i∈Q.vars)
  (hder:Derived d R Q)(hp:b<p)(hP:P≠ ⊤)(hq:Q∈P):
  ∃F k a,Law F k b a∧k≤ i∧a-k.val≤w-i.val∧Derived d R F∧F∈P∧pderiv k F∉P:=by
 induction b using Nat.strong_induction_on generalizing Q i w with
 | ind b ih=>
  by_cases hd:pderiv i Q∈P
  · have hz:=aoT (h.agv.trans_lt hp) hi
    have hv:=apa hP hd hz
    let k:=(pderiv i Q).vars.max' hv
    have hk:k∈(pderiv i Q).vars:=max'_mem _ _
    have hl:Law (pderiv i Q) k (b-1) (w-i.val):=
     ⟨acP ((abo.acJ h.agv).pd i),h.index.pd i,
      fun _ ha=>le_max' _ _ ha⟩
    have hb:0<b:=by
     have hi':Q.degreeOf i≠0:=mem_vars_iff_degreeOf_ne_zero.mp hi
     exact(Nat.pos_of_ne_zero hi').trans_le ((degreeOf_le_totalDegree Q _).trans h.agv)
    obtain⟨F,m,t,hf,hm,ht,hf',h₁,h₂⟩:=ih (b-1) (by omega) hl hk (hder.pd i) (by omega) hd
    exact⟨F,m,t,⟨hf.agv.trans (by omega),hf.index,hf.upper⟩,
     hm.trans (acB h.upper _ hk),ht.trans (Nat.sub_le _ _),hf',h₁,h₂⟩
  exact⟨Q,i,w,h,le_rfl,le_rfl,hder,hq,hd⟩
theorem afQ.avF
  (h:afQ B P T j s v l c m)(hc:af0 B l s v)
  (hx:∀z∈T,Aligned d (j z) 3)(hb:3*b≤ m)(hQ:Law Q i b w)
  (hder:Derived d R Q)(hq:Q∈P)(h₁:pderiv i Q∉P):
  ∃F a,Law F 3 b a∧a-3≤w-i.val∧Derived d R F∧F∈P∧pderiv 3 F∉P:=by
 generalize he:3-i.val=k
 induction k using Nat.strong_induction_on generalizing i w Q with
 | ind k ih=>
  by_cases hi:i=3
  · subst i
    exact⟨Q,w,hQ,le_rfl,hder,hq,h₁⟩
  let a:Coord:=⟨i.val+1,by omega⟩
  have ha:i.val+1=a.val:=rfl
  let F:=dr d 1 (after a) Q
  have hF:Law F a b (w+1):=hQ.next (ae5 ha)
  have hf:F∈P:=by
   apply h.contains (hc.avy F) (t:=1) Dp
    (by have:=hF.agv;omega)
   intro z hz
   rw[afF,aeval_eq_eval]
   exact avE hQ.upper (ae5 ha) ((hx z hz).sub (by omega))
    (by rw[←aeval_eq_eval];exact h.agI z hz Q hq)
  have hf':pderiv a F∉P:=by
   unfold F
   rwa[avD d hQ.upper ha]
  obtain⟨G,t,hg,h₂,h₃,h₄,h₅⟩:=
   ih (3-a.val) (by omega) hF (hder.up a) hf hf' rfl
  exact⟨G,t,hg,by omega,h₃,h₄,h₅⟩
theorem afQ.full[CharP E p]
  (h:afQ B P T j s v l c m)(hc:af0 B l s v)
  (hx:∀z∈T,Aligned d (j z) 3)(hb:3*b≤ m)(hQ:Law Q 3 b w)
  (hi:3∈Q.vars)(hp:b<p)(hq:Q∈P):
  ∃F a,Law F 3 b a∧a-3≤w-3∧Derived d Q F∧F∈P∧pderiv 3 F∉P:=by
 obtain⟨F,k,t,hF,_,h₁,h₂,h₃,h₄⟩:=
  hQ.trace hi (Derived.base (d:=d) (H:=Q)) hp h.prime.ne_top hq
 obtain⟨G,a,hG,h₅,h₆,h₇,h₈⟩:=h.avF hc hx hb hF h₂ h₃ h₄
 exact⟨G,a,hG,h₅.trans h₁,h₆,h₇,h₈⟩
end aaa
end
end
section
/-! The implicit motion on a full regular branch controls weighted
orders, both speeds, and the distinguished equation itself. -/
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
variable{M:aeH E Coord}{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
def aeH.differential(M:aeH E Coord)(d:Derivation ℤ E E):=dr d M.D M.v
theorem aeH.Small.ai0{W:Coord→ℕ}{k:ℕ}(h:M.Small W s)
  (hQ:abo W (k*s) Q):
  abo W ((k+1)*s) (M.differential d Q):=by
 rw[Nat.succ_mul]
 exact adX _ _ _ h.denom h.acz hQ
theorem aeH.aga(h₁:M.Small B.S s)(h₂:M.Small B.T v)
  (h:∀z∈T,M.Regular d (j z)):avf B (M.differential d) T j s v:=
 ⟨fun {_ _} hf=>⟨h₁.ai0 hf.first,h₂.ai0 hf.second⟩,
  fun z hz=>Tangent.agM (h z hz).acz 1⟩
theorem agi(x:Coord→E):an8 3 x=x:=by
 funext k
 rw[an8,ite_eq_left (by omega)]
def agF(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):=
 Implicit.agt d (after 3) Q 3 0
theorem avK(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):
  (agF d Q).differential d Q=0:=by
 have h:=Implicit.an5 d (after 3) Q 3
 rw[Implicit.delta,aeJ] at h
 unfold agF aeH.differential
 rw[aeJ]
 simp only[Implicit.agt,mul_assoc]
 rw[←mul_sum,←mul_add,h,mul_zero]
theorem Aligned.agj(ha:Aligned d x 3)
  (hQ:eval x Q=0)(hA:eval x (pderiv 3 Q)≠0):
  (agF d Q).Regular d x:=
 by simpa only[agi,agF] using ha.regular (fun _ _=>by omega) hQ hA
theorem Law.aga(hQ:Law Q 3 b w)(hc:af0 B l s v)
  (hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hx:∀z∈T,Aligned d (j z) 3)
  (hq:∀z∈T,eval (j z) Q=0)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0):
  avf B ((agF d Q).differential d) T j s v:=
 aeH.aga (by rw[hc.first];exact hQ.first hc.agv hb)
  (by rw[hc.second];exact hQ.second hw)
  (fun z hz=>(hx z hz).agj (hq z hz) (ha z hz))
theorem afQ.avv[CharP E p][Infinite E]
  (h:afQ B P T j s v l c m)(hs:af0 B l s v)(hp:18700<p)
  (hr:49584≤ m)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hx:∀z∈T,Aligned d (j z) 3)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤251)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤251)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent ((agF d Q).differential d) P:=by
 have hv (z:K) (hz:z∈T):eval (j z) Q=0:=by
  rw[←aeval_eq_eval];exact h.agI z hz Q hH
 refine h.avL hs (hQ.aga hs hb hw hx hv ha) hp hr hH hH'
  (hQ.agv.trans bmax) (by rw[avK];exact Ideal.zero_mem _) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans Dp,
  fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz R hR⟩
end aaa
end
end
section
/-! The shifted determinant vanishes on every surface above its target
price. On the regular graph there is margin for two million derivatives. -/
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
variable{M:aeH E Coord}{c:ℚ}
def aeH.check(M:aeH E Coord)(d:Derivation ℤ E E)
  {f:Family}(basis:f.Basis)(ι:K →+* E)(u:E)(n y:ℕ):=
 (square (basis.anr ι u M.D (M.flow d) n) (basis.ans ι u M.D (M.flow d) n)
  (y+basis.d) (y-basis.d)).det
theorem aeH.Small.check{W:Coord→ℕ}(h:M.Small W s)(d:Derivation ℤ E E)
  (basis:f.Basis)(ι:K →+* E)(u:E){y:ℕ}
  (hy:basis.d≤y)(hn:2*y≤n):
  abo W ((y*y+2*y-basis.d*basis.d)*s) (M.check d basis ι u n y):=by
 have hh:=(basis.ant (G:=M.flow d) (n:=n) ι u h.denom
  (fun _ _=>h.flow d _)).square hy hn
 have he:y*y+2*y-basis.d*basis.d=y*y-basis.d*basis.d+2*y:=by
  have:=Nat.mul_le_mul hy hy
  omega
 rw[he,add_mul]
 exact hh
theorem afR.check(h:afR f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (basis:f.Basis){y δ:ℕ}(hδ:18836=δ)(hy:δ≤y)(hn:2*y≤n):
  ∀z∈T,M.check d basis ι u n y∈afE (j z) (y-δ):=by
 intro z hz
 have hc:∀a∈T,j a M.value=(translate ι u (f.g a)).coeff 0:=
  by rw[h₀];exact h.init
 have hh:=M.aow hm hc h.constant h.unit h.char z hz
 exact(basis.anv ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn
theorem afQ.singular(h:afQ B P T j s v l c r.agK)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  M.check d basis ι u n r.x∈P:=by
 obtain⟨hd,hx,_⟩:=hr.aay
 have h':basis.d≤r.x:=hd.trans (le_trans Dp hx)
 have hfee:af2 B s v (M.check d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.check _ _ _ _ h' hn,hv.check _ _ _ _ h' hn⟩
 have ht:=hr.af7.1
 have hw:18836<r.x:=by omega
 generalize hδ:(18836:ℕ)=δ at hw ht
 exact h.contains hfee (t:=r.x-δ) (by omega)
  (ht.le.trans_eq (mul_comm _ _)) (hJ.check hm h₀ basis hδ hw.le hn)
theorem afQ.avM(h:afQ B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:afR f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  af1 (M.differential d) P 1600000 (M.check d basis ι u n r.x):=by
 obtain⟨hd,hx,_⟩:=hr.aay
 have h':basis.d≤r.x:=hd.trans (le_trans Dp hx)
 have hfee:af2 B s v (M.check d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.check _ _ _ _ h' hn,hv.check _ _ _ _ h' hn⟩
 have ht:=hr.af7.2.1
 have hw:18836<r.x:=by omega
 generalize hδ:(18836:ℕ)=δ at hw ht
 exact h.agJ hfee (t:=r.x-δ) (by omega)
  (by rw[mul_comm _ r.graph];omega)
  (hJ.check hm h₀ basis hδ hw.le hn)
  (fun z hz=>Tangent.agM (hm z hz).acz _) (aeH.aga hs hv hm).deriv
end aaa
end
end
section
/-! Reduction of the strong surface estimate to the singular determinant
on an invariant surface. -/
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
variable{R:MvPolynomial Coord E}{c:ℚ}
structure Invariant(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:aeQ)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) r.agK
 jets:afR f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(agF d Q).Regular d (j z)
 speed₁:(agF d Q).Small B.S s
 speed₂:(agF d Q).Small B.T v
 tangent:Tangent ((agF d Q).differential d) P
 singular:(agF d Q).check d basis ι u n r.x∈P
theorem afR.toInvariant[CharP E p][Infinite E]
  (h:afR f ι u d j T 3 n)(hs:af0 B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hp:18700<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤251)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤251)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0)
  (ht:afQ B P T j s v l ((r.c+1:ℚ)/l) r.agK):
  Invariant P T basis ι u d j n r B l s v Q:=by
 have h₁:(agF d Q).Small B.S s:=by rw[hs.first];exact hQ.first hs.agv hb
 have h₂:(agF d Q).Small B.T v:=by rw[hs.second];exact hQ.second hw
 have hv (z:K) (hz:z∈T):(agF d Q).Regular d (j z):=
  (h.aeW z hz).agj (by rw[←aeval_eq_eval];exact ht.agI z hz Q hH) (ha z hz)
 exact⟨ht,h,hH,hH',hv,h₁,h₂,ht.avv hs hp hr.aay.2.2.2.2.2.1
  hQ hb hw h.aeW ha hH hH' bmax hR hR' hR'' haux,
  ht.singular hr hn h hv rfl h₁ h₂⟩
end aaa
end
end
section
/-! Numerical endpoint after discarding the zero separant. -/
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
theorem aeQ.Valid.avJ{m:ℕ}(h:r.Valid m):
  ((r.c+1:ℚ)/l)*(r.agK/l)+((r.c+1:ℚ)/l)*(1/l) ≤
   7732000000/(l:ℚ)^2:=by
 rw[div_mul_div_comm,div_mul_div_comm,←add_div,pow_two]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have hh:=h.af7.2.2.1
 have hk:=h.anE
 have ht:(r.c+1)*r.agK+(r.c+1)*1≤7732000000:=by omega
 exact_mod_cast ht
theorem aeQ.Valid.avI{m:ℕ}(h:r.Valid m):
  ((r.c+1:ℚ)/l)*(r.agK/l)≤7732000000/(l:ℚ)^2:=
 by
  have hk:0≤((r.c+1:ℚ)/l)*(1/l):=by positivity
  exact(le_add_of_nonneg_right hk).trans h.avJ
end aaa
end
end
section
/-! A conditional surface estimate with only the regular invariant
determinant obstruction remaining. The auxiliary equation can have any
degree up to the stated physical cap. -/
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
theorem afR.avN[CharP E p][Infinite E]
  (h:afR f ι u d j T 3 n)(hs:af0 B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hn':2*r.beta≤n)
  (hl:l≤r.c)(hp:18700<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hi:3∈Q.vars)(bmax:b≤251)(hq:Prime Q)
  (haux:∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (j z) F=0)
  (hex:∀P,Q∈P→ ∀S⊆T, ∀F,Derived d Q F →
   Invariant P S basis ι u d j n r B l s v F→False):
  aeR (B.aeX E) (Ideal.span {Q}) T j (fun _=>1) 2 (7732000000/(l:ℚ)^2):=by
 intro P hP hprime hdim
 let U:=agn P T j
 let C:=(r.c+1:ℚ)/l
 let A:=C*((r.agK:ℚ)/l)
 let M:=coeff (B.aeX E) P 2
 have hm:0≤M:=amq hdim.le
 have hC:0≤C:=by unfold C;positivity
 have hU:U⊆T:=ago
 have hv (z:K) (hz:z∈U):j z∈zeroLocus E P:=(agr.mp hz).2
 have hj:=h.sub hU (le_refl 3)
 have hc:=((hj.curve hQ hi (by omega:b<p) hs hb hw hr hn' hl).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self Q)
 rw[←agp]
 by_cases hh:Cap (load P U j (fun _=>1)) 2 (A*M)
 · exact af5 hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.avI hm)
 have he:afQ B P U j s v l C r.agK:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,hh⟩
 have hR:49584≤r.agK:=hr.aay.2.2.2.2.2.1
 obtain⟨F,a,hf,hf',hder,hmem,hunk⟩:=
  he.full hs hj.aeW (by omega) hQ hi (by omega:b<p) hbase
 let S:=U.filter (fun z=>eval (j z) (pderiv 3 F)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hwt:2*(a-3)+1≤v:=by omega
 have ha:Cap (load P S j (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':afQ B P S j s v l C r.agK:=
   ⟨hprime,hdim,fun z hz=>hv z (hS hz),hs.pos,hs.horizontal,hs.vertical,
    hC,hc.sub hS,h'⟩
  obtain⟨G,hg,hg',hg''⟩:=haux
  apply hex P hbase S (Subset.trans hS hU) F hder
  exact(hj.sub hS (le_refl 3)).toInvariant hs hr hn hp hf hb hwt
   (fun z hz=>(mem_filter.mp hz).2) hmem hunk bmax hbase hq (hQ.agv.trans bmax)
   ⟨G,hg,hg',fun z hz=>hg'' z (hU (hS hz))⟩ he'
 have ht:=hc.discard (d:=2) hC Dp le_rfl hprime hdim hunk
  (hf.allowed hs hb hwt) (a:=A) ha
 exact af5 ht (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.avJ hm)
end aaa
end
end
section
/-! The coordinate field of an invariant component inherits a derivation.
Its translated stream satisfies the full coefficient recurrence, as soon
as the velocity denominator has its prescribed derivative. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
structure Orbit(φ:MvPolynomial (Fin 4) E →+* F) (M:aeH E (Fin 4))
  (d:Derivation ℤ E E)(δ:Derivation ℤ F F):Prop where
 coeff:∀P,φ (M.differential d P)=φ M.D*δ (φ P)
 denom:φ M.D≠0
 rate:φ M.R=δ (φ M.D)
namespace Orbit
theorem agf(h:Fractions φ)(ht:Tangent (M.differential d) (RingHom.ker φ))
  (hu:φ M.D≠0)(hr:φ (M.differential d M.D)=φ M.D*φ M.R):
  ∃δ,Orbit φ M d δ:=by
 obtain⟨D,hD⟩:=h.extend ht
 let δ:Derivation ℤ F F:=(φ M.D)⁻¹•D
 have he (P:MvPolynomial (Fin 4) E):φ (M.differential d P)=φ M.D*δ (φ P):=by
  change _=φ M.D*((φ M.D)⁻¹*D (φ P))
  rw[←mul_assoc,mul_inv_cancel₀ hu,one_mul,hD]
 exact⟨δ,he,hu,mul_left_cancel₀ hu (hr.symm.trans (he _))⟩
theorem base(h:Orbit φ M d δ)(c:E):
  δ (φ (C c))=φ (C (d c)):=by
 apply mul_left_cancel₀ h.denom
 rw[←h.coeff,aeH.differential,acD,map_mul]
theorem avG(δ:Derivation ℤ F F)(a z y:F)(i:ℕ)
  (ha:a≠0)
  (h:a^(i+1)*y=(i+1:F)⁻¹*(a*δ (a^i*z)-(i:F)*(δ a*(a^i*z))))
  (hi:(i+1:F)≠0):
  δ z=(i+1:F)*y:=by
 have h₀:=advance δ a z (δ z/(i+1:F)) i hi (by rw[mul_div_cancel₀ _ hi])
 rw[mul_assoc (i:F)] at h₀
 have he:=mul_left_cancel₀ (pow_ne_zero (i+1) ha) (h.trans h₀)
 rw[he,mul_div_cancel₀ _ hi]
theorem horizontal(h:Orbit φ M d δ)(hc:∀i,i+1<n→(i+1:E)≠0):
  atE δ (n-1) (anG φ M.D (M.flow d) n):=by
 rw[atE.auO]
 intro i hi
 have hi':i+1<n:=by omega
 have hi₀:(i+1:F)≠0:=by
  have he:=(map_ne_zero_iff (φ.comp MvPolynomial.C)
   (RingHom.injective _)).mpr (hc i hi')
  simpa using he
 apply avG _ (φ M.D) _ _ _ h.denom _ hi₀
 have hh:=anH h.denom (M.flow d) _ hi'
 rw[aeH.flow,aeH.step,←aeH.differential,map_mul,map_sub,map_mul,map_mul,h.coeff,
  h.rate,anH h.denom _ i (by omega:i<n)] at hh
 have he:φ (C (i+1:E)⁻¹)=(i+1:F)⁻¹:=by
  change (φ.comp C) _=_
  rw[map_inv₀,map_add,map_natCast,map_one]
 rw[he] at hh
 simpa only[map_natCast,map_add,map_one] using hh.symm
end Orbit
end aaa
end
end
section
/-! A short singular interpolation window on an invariant component
continues all the way through any Taylor prefix below the characteristic. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}
theorem continuation
  (hc:∀i<n,(i+1:E)≠0)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W)
  (h₁:atE d n V)(h₂:atE d n W)
  (hx:k<x)(hn:2*x≤n+1)
  (hs:(square V W (x+k) (x-k)).det=0):
  ∃y,k≤y∧y<x∧ ∃q:Primitive V W k y (n+1),
   ai3 d q.A=0∧ai3 d q.B=0:=by
 obtain⟨A,B,ha⟩:=avi hx hs
 obtain⟨y,hy,hxy,⟨p⟩⟩:=au5 ha hv hw
 have hd:2*y+1≤n:=by omega
 obtain⟨q,hA,hB⟩:=p.normalized hv (h₁.mono hd) (h₂.mono hd)
 have H:=(h₁.mul (atE.of_zero hA)).add (h₂.mul (atE.of_zero hB))
 have hcontact:=H.at9 (X_pow_dvd_iff.mp q.adO 0 (by omega)) hc
 exact⟨y,hy,hxy,⟨q.A,q.B,q.ak2,q.auE,q.gcd,
  q.aj7,q.aj8,q.full,hcontact⟩,hA,hB⟩
theorem avq(hn:2*x≤n)(hc:∀i,i+1<n→(i+1:E)≠0)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W)
  (h₁:atE d (n-1) V)(h₂:atE d (n-1) W)
  (hx:k<x)(hs:(square V W (x+k) (x-k)).det=0):
  ∃y,k≤y∧y<x∧ ∃q:Primitive V W k y n,
   ai3 d q.A=0∧ai3 d q.B=0:=by
 have hh:=continuation (n:=n-1) (fun i hi=>hc i (by omega)) hv hw h₁ h₂ hx (by omega) hs
 rwa[Nat.sub_add_cancel (by omega:1≤n)] at hh
end aaa
end
end
section
/-! The reconstructed pair over the differential field of a prime. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
def af4(φ:MvPolynomial (Fin 4) E →+* F):E →+* F:=
 φ.comp MvPolynomial.C
def row(φ:MvPolynomial (Fin 4) E →+* F)(ι:K →+* E)(u:E)
  (G:Polynomial F)(P Q:Polynomial K):=
 (translate ι u P).map (af4 φ)-(translate ι u Q).map (af4 φ)*G
abbrev avh(φ:MvPolynomial (Fin 4) E →+* F) (b:f.Basis)
  (ι:K →+* E)(u:E)(G:Polynomial F)(x n:ℕ):=
 Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n
namespace Orbit
variable(h:Orbit φ M d δ)
include h
theorem avP(hc:∀a,d (ι a)=0)(hu:d u=1)(P:Polynomial K):
  ai3 δ ((translate ι u P).map (af4 φ))=0:=by
 have hρ (a:E):δ (af4 φ a)=af4 φ (d a):=h.base a
 ext i
 rw[ava,coeff_map,coeff_map,hρ,aoQ hc hu,
  map_mul,map_add,map_natCast,map_one,sub_self,coeff_zero]
theorem avu(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)(P Q:Polynomial K):
  atE δ (n-1) (row φ ι u (anG φ M.D (M.flow d) n) P Q):=
 (atE.of_zero (n:=n-1) (h.avP hc hu P)).sub
  ((atE.of_zero (n:=n-1) (h.avP hc hu Q)).mul (h.horizontal hchar))
theorem pair (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, ak0 ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ af4 φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.check d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : avh φ b ι u (anG φ M.D (M.flow d) n) y n,
        ai3 δ q.A = 0 ∧ ai3 δ q.B = 0 := by
  have hh := b.anu ι u hf (φ:=φ) (ρ:=af4 φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [aeH.flow];exact hm) (by omega : 0<n)
  have hv := (hh.ak6.alG (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (af4 φ) (af4 φ).injective).mpr (hchar i hi)
  have hm₁ := h.avu hc hu hchar b.P b.Q
  have hm₂ := h.avu hc hu hchar b.R b.S
  exact avq (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.akF hh.akG hm₁ hm₂ hx hv
end Orbit
end aaa
end
end
section
/-! Applying the reconstructed pair to a moving scalar surface. -/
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
theorem afQ.agu (h : afQ B (RingHom.ker φ) T j s v l c m)
    (h₁ : 1 ≤ c*((m:ℚ)/l)) (hi : Set.InjOn (fun z => j z 0) (T : Set K)) :
    ∀ a, φ (MvPolynomial.X 0) ≠ af4 φ a := by
  intro a ha
  have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr ha
  have he (z : K) (hz : z ∈ T) : j z 0 = a := by
    have h' := h.agI z hz _ hx
    rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht : T.card ≤ 1 := card_le_one.mpr fun z hz y hy => hi hz hy
    ((he z hz).trans (he y hy).symm)
  exact h.agd (agq h.dim_eq (le_trans (by exact_mod_cast ht) h₁))
theorem agH(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):
  (agF d Q).differential d (agF d Q).D =
   (agF d Q).D*(agF d Q).R:=by
 have he (P:MvPolynomial Coord E):
   (agF d Q).differential d P =
    pderiv 3 Q*(Implicit.delta d (after 3) Q 3 P):=by
  unfold agF aeH.differential Implicit.delta
  rw[aeJ,aeJ]
  simp only[Implicit.agt,mul_add,mul_sum,mul_assoc]
 rw[he]
 simp only[agF,Implicit.agt,Derivation.leibniz,smul_eq_mul]
 ring
structure afV(φ:MvPolynomial Coord E →+* F) (basis:f.Basis)
  (ι:K →+* E)(u:E)(M:aeH E Coord)(d:Derivation ℤ E E)
  (n x:ℕ) where
 deriv:Derivation ℤ F F
 orbit:Orbit φ M d deriv
 agu:∀a,φ (MvPolynomial.X M.value)≠af4 φ a
 clear:Fractions φ
 size:ℕ
 lower:basis.d≤ size
 upper:size<x
 pair:avh φ basis ι u (anG φ M.D (M.flow d) n) size n
 left:ai3 deriv pair.A=0
 right:ai3 deriv pair.B=0
theorem Invariant.agB(h:Invariant P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.agK):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (afV φ basis ι u (agF d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.agl.prime
 have hD:φ (agF d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[agH,map_mul])
 have hl':=h.agl.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.agK:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.agl.agu (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end aaa
end
end
section
/-! Normalization at infinity and translation back to the independent physical variable. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
def back(ρ:E →+* F)(u:E)(z:F)(A:Polynomial F):=
 C z*taylor (-(ρ u)) A
theorem avk(u y:E)(z:F):
  eval (ρ y) (back ρ u z A)=z*eval (ρ (y-u)) A:=by
 rw[back,eval_mul,eval_C,taylor_eval,map_sub,sub_eq_add_neg]
theorem avj(ρ:E →+* F)(u:E){z:F}(hz:z≠0)(A:Polynomial F):
  (back ρ u z A).natDegree=A.natDegree:=by
 rw[back,natDegree_C_mul hz,natDegree_taylor]
theorem avl{δ:Derivation ℤ F F}{u:E}
  (hu:δ (ρ u)=1)(hA:ai3 δ A=0){z:F}(hz:δ z=0):
  ab0 δ (back ρ u z A)=0:=by
 rw[back,Derivation.leibniz,au9 hu hA,ab1,hz,map_zero,smul_zero,smul_zero,zero_add]
theorem avn(ρ:E →+* F)(u:E)(hA:A≠0):
  (back ρ u A.leadingCoeff⁻¹ A).coeff A.natDegree=1:=by
 rw[back,coeff_C_mul,coeff_taylor_natDegree,
  inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hA)]
theorem avm{δ:Derivation ℤ F F}{v:F}
  (hv:δ v=1)(hA:ai3 δ A=0):δ A.leadingCoeff⁻¹=0:=by
 have h:=congrArg (fun p:Polynomial F=>p.coeff A.natDegree) (au9 hv hA)
 rw[ab2,coeff_taylor_natDegree,coeff_zero] at h
 rw[Derivation.leibniz_inv,h]
 simp
theorem Common.back[Infinite E](H:Common φ ρ e D P Q A B)
  (h:ajS w c s n P Q)(hD:abo w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (u:E){z:F}(hz:z≠0):
  ∃v:F,v≠0∧ ∀(y:Fin k→Bool) (l:Fin k→ℕ),
   ajh φ w (alZ d x k (x+d)*c+m*s)
    (v * ∏i,(if y i then aaa.back ρ u z A else aaa.back ρ u z B).coeff (l i)):=by
 let g:=((φ D)^aj3 a b)⁻¹*(φ D)^alX (x+d) k*H.c
 have hg:g≠0:=mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
   (pow_ne_zero _ H.unit)) H.ne
 refine⟨g*(z^k)⁻¹,mul_ne_zero hg (inv_ne_zero (pow_ne_zero _ hz)),fun y l=> ?_⟩
 refine ajh.avB H.coeff
  (fun i=>if y i then aaa.back ρ u z A else aaa.back ρ u z B) _ ?_ l
 intro p hp
 have he (i:Fin k):
   eval (ρ (p i)) (if y i then aaa.back ρ u z A else aaa.back ρ u z B) =
   z*eval (ρ (p i-u)) (if y i then A else B):=by
  cases hy:y i<;>exact avk _ _ _
 simp_rw [he]
 rw[prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc g,
  inv_mul_cancel_left₀ (pow_ne_zero _ hz)]
 exact H.at2 h hD ha hb hm hd hn (fun i=>p i-u)
  (fun _ _ h=>hp (sub_left_inj.mp h)) y
end aaa
end
end
section
/-! Block degree bound with the same constants for scalar and graph motions. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:aeH E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:aeQ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.Basis}
theorem aeQ.Valid.block(h:r.Valid a)(hk:k=1000000)
  (hd:a≤x)(hx:x<r.x)(s:ℕ):
  alZ a x k (x+a)*s+(2*x+k)*s≤k*(51000*s):=by
 rw[←add_mul,←mul_assoc]
 apply Nat.mul_le_mul_right
 obtain⟨_,_,_,_,hh⟩:=h.af7
 have h1:=Nat.mul_le_mul hd hd
 have h2:=Nat.mul_le_mul hx.le hx.le
 unfold aeQ.wt at hh
 unfold alZ
 rw[←hk] at hh
 have he:k*51000=51000000000:=by rw[hk]
 rw[he]
 have h3:=Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
 rw[mul_comm k (x+a)]
 rw[show r.x+a+2=(r.x+a)+2 from rfl,add_mul] at hh
 omega
namespace afV
variable(h:afV φ b ι u M d n x)
def A:=back (af4 φ) u h.pair.A.leadingCoeff⁻¹ h.pair.A
def B:=back (af4 φ) u h.pair.A.leadingCoeff⁻¹ h.pair.B
include h in
theorem center(hu:d u=1):h.deriv (af4 φ u)=1:=by
 have he:h.deriv (af4 φ u)=af4 φ (d u):=h.orbit.base _
 rw[he,hu,map_one]
include h in
theorem fixed(hu:d u=1):ab0 h.deriv h.A=0∧ab0 h.deriv h.B=0:=
 let hf:=avm (h.center hu) h.left
 ⟨avl (h.center hu) h.left hf,avl (h.center hu) h.right hf⟩
include h in
theorem normalized:h.A.coeff h.pair.A.natDegree=1:=
 avn _ _ h.pair.ak2
theorem avo [Infinite E] (g : afV φ b ι u M d n r.x)
    (hr : r.Valid b.d) (hk : k = 1000000)
    (hf : ∀ i, ak0 ι u i ≠ 0) (hn : 2*r.x+k ≤ n) (hs : M.Small w s) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      ajh φ w (k*(51000*s)) (v * ∏ i,(if y i then g.A else g.B).coeff (l i)) := by
  have hd := g.lower
  have hx := g.upper
  have hk' : 0 < k := by omega
  have hm : 2*g.size+k ≤ n := by omega
  let e : (Fin (2*g.size+k) ⊕ Fin k) ≃ Col (g.size+b.d+k) (g.size-b.d+k) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.anu ι u hf (φ:=φ) (ρ:=af4 φ) (G:=M.flow d)
    (fun _ => rfl) g.orbit.denom (by rw [aeH.flow];exact g.agu) (by omega : 0<n)
  let H := Classical.choice (g.pair.common hh.coeff hh.ak6 hh.akF
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.ant (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := H.back hc hs.denom rfl (by omega) rfl hd hm u
    (inv_ne_zero (leadingCoeff_ne_zero.mpr g.pair.ak2))
  refine ⟨v,hv,fun y l => ?_⟩
  obtain ⟨p,hp,he'⟩ := he y l
  exact ⟨p,hp.mono (hr.block hk hd hx _),he'⟩
end afV
end aaa
end
end
end
