-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc016
import Mathlib.FieldTheory.IsSepClosed
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
/-! The mixed section inequality, its finite product counterpart,
and the exact Hilbert coefficient of the quotient along the tile ray. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Box
variable{B:Box Coord}{x:Coord→E}{s t:ℕ}
open BM
def arh(B:Box Coord)(P:Ideal (MvPolynomial Coord E))(a b m:ℕ):ℚ:=
 (B.size P (B.a*m+a) (B.b*m+b):ℚ)-B.size P (B.a*m) (B.b*m)
def Mixed(B:Box Coord)(P:Ideal (MvPolynomial Coord E))(a b:ℕ)(M:ℚ):=
 ∀n:ℕ,aAy (B.arh P (n*a) (n*b)) 2 (n*M)
def aBA(B:Box Coord)(P:Ideal (MvPolynomial Coord E))(m:ℕ):ℚ:=
 (B.size P (B.a*m) (B.b*m):ℚ)
theorem ray(B:Box Coord)(h:dim P≤d):
  aAy (B.aBA P) d (coeff (B.aeX E) P d):=
 ⟨_,((B.aeX E).dimension P).trans_le h,rfl,B.aAg P⟩
theorem Mixed.agx{M:ℚ}(hm:Mixed B P a b M)(hp:P.IsPrime)(hd:dim P=3)
  (hF:F∉P)(hf:F∈B.frame E a b):
  coeff (B.aeX E) (P⊔Ideal.span {F}) 2≤M:=by
 have h:=hm 1
 rw[one_mul,one_mul,Nat.cast_one,one_mul] at h
 have hI:dim (P⊔Ideal.span {F})≤2:=(an4 hp hF).trans_eq (by rw[hd])
 refine(B.ray hI).compare h (Eventually.of_forall (fun m=> ?_))
 rw[aBA,arh,le_sub_iff_add_le]
 exact_mod_cast B.aA4 hp hF hf _ _
def aBu(P:Ideal (MvPolynomial Coord E))(V:Submodule E (MvPolynomial Coord E)):=
 finrank E (V.map (Ideal.Quotient.mkₐ E P).toLinearMap)
theorem Standard.ai0(h:Standard B)(hx:aAx P x)
  (hV:V≤B.frame E a b)
  (hg:0<aBu P V)(hn:0<n)(m:ℕ):
  27*(B.aBA P m)^2*aBu P V*(n:ℚ)^3 ≤
   (B.arh P (n*(a+3)) (n*(b+3)) (m+1) +
    B.arh P B.a B.b m -
    B.aBA (P⊔generated (B.augment V a b)^n) (m+1))^3:=by
 let _:=Submodule.finiteDimensional_of_le hV
 let I:=P⊔generated (B.augment V a b)^n
 let i:=B.a*(m+1)+n*(a+3)
 let j:=B.b*(m+1)+n*(b+3)
 let hi:P≤I:=le_sup_left
 have h₁:=hx.aaK hn hg (B.size_pos hx.prime (B.a*m) (B.b*m))
  (fun _ hu=>h.enlarge hV x hu)
  (fun _ hr _ hv=>h.aBa hr hv x)
 apply le_trans h₁
 have h₂:B.size I (B.a*(m+1)) (B.b*(m+1)) +
   finrank E (B.aA8 hi i j)≤B.size P i j:=
  (Nat.add_le_add_right (B.aA3 _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _).trans_eq
   (B.aA7 hi i j)
 let u:ℚ:=B.size P (B.a*m) (B.b*m)
 have h₃:(finrank E (B.aA8 hi i j):ℚ)-u ≤
   (B.size P i j:ℚ)-u-B.aBA I (m+1):=by
  have h':B.aBA I (m+1)+(finrank E (B.aA8 hi i j):ℚ)≤B.size P i j:=by
   unfold aBA;exact_mod_cast h₂
  linarith only[h']
 have he:B.arh P (n*(a+3)) (n*(b+3)) (m+1)+B.arh P B.a B.b m =
   (B.size P i j:ℚ)-u:=by
  rw[arh,arh]
  unfold i j u
  rw[Nat.mul_succ B.a,Nat.mul_succ B.b,sub_add_sub_cancel]
 rw[he]
 exact(Odd.pow_le_pow (by decide:Odd 3)).mpr h₃
end Box
end aaa
end
end
section
/-! A doubled graph tile loses one or two outer layers.
The second case recovers one index column across all inner layers. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
variable{E:Type} [Field E]{F H:MvPolynomial Coord E}
def aBV(s v t n:ℕ):=tri (↑(s*(2*n+t))) (↑(v*(2*n+t))) 0
theorem aBW(s v t:ℕ):aAy (aBV s v t) 3 ((2*(s:ℚ)-v)*(v:ℚ)^2):=by
 have hh:=((aAy.line (2*s-v) (s*t+1-(v:ℚ)*t/2)).mul
  ((aAy.line (2*v) (v*t+2:ℚ)).power 2)).scale (1/4)
 rw[show(2*s-v)*(2*(v:ℚ))^2*(1/4)=(2*s-v)*(v:ℚ)^2 by ring] at hh
 refine hh.replace (Eventually.of_forall (fun n=> ?_))
 unfold aBV tri
 push_cast
 ring
structure aBd(B:Box Coord) (s v:ℕ):Prop where
 wide:v≤ s
 pos:0<v
 first:B.S=four s
 second:B.T=three v
 left:B.a=2*s
 right:B.b=2*v
namespace aBd
variable(h:aBd B s v)
include h
theorem aBO(hF:F≠0)(hf:H∣F)(hcap:F∈B.frame E a b)
  (h₁:a+c=s*(2*n))(h₂:b+d=v*(2*n)):
  B.aBA (Ideal.span {H}) n+raw s v c d≤(raw s v (s*(2*n)) (v*(2*n)):ℚ):=by
 have hh:=azI hF hf hcap c d
 rw[h₁,h₂,azx h.first h.second h.pos,azx h.first h.second h.pos] at hh
 rw[Box.aBA,h.left,h.right,mul_comm 2 s,mul_comm 2 v,mul_assoc,mul_assoc]
 exact_mod_cast hh
theorem aBo(hF:F≠0)(hf:H∣F)(hcap:F∈B.frame E s v)(n:ℕ):
  B.aBA (Ideal.span {H}) (n+1)≤aBV s v 2 n:=by
 have hh:=h.aBO hF hf hcap (n:=n+1) (c:=s*(2*n+1)) (d:=v*(2*n+1)) (by ring) (by ring)
 have hs:=aAi (Nat.mul_le_mul_right (2*n+2) h.wide)
 rw[Nat.mul_succ 2 n,show 2*n+2=2*n+1+1 by omega,Nat.mul_succ s (2*n+1),
  Nat.mul_succ v (2*n+1),aAb h.pos,Nat.cast_add,←Nat.mul_succ s,←Nat.mul_succ v] at hh
 exact(le_of_add_le_add_right hh).trans hs
theorem aBS(hv:1<v)(hF:F≠0)(hf:H∣F)
  (hcap:F∈B.frame E (2*s) (2*v-1))(n:ℕ):
  B.aBA (Ideal.span {H}) (n+1)≤aBV s v 2 n+aBV s v 1 n -
   (shell s v*8)*(n:ℚ)^3:=by
 have hh:=h.aBO hF hf hcap (n:=n+1) (c:=s*(2*n)) (d:=v*(2*n)+1) (by ring)
  (by rw[←add_assoc,add_right_comm,Nat.sub_add_cancel (by omega)];ring)
 rw[Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,Nat.mul_succ s,Nat.mul_succ v,
  aAb h.pos,Nat.cast_add] at hh
 have hstep:raw s v (s*(2*n+1)) (v*(2*n+1)) =
   slice (s*(2*n+1)) (v*(2*n+1))+raw s v (s*(2*n)) (v*(2*n)):=by
  rw[Nat.mul_succ,Nat.mul_succ,aAb h.pos]
 rw[hstep,Nat.cast_add (slice _ _),←Nat.mul_succ s,←Nat.mul_succ v] at hh
 have h₁:=aAi (Nat.mul_le_mul_right (2*n+1) h.wide)
 have h₂:=aAi (Nat.mul_le_mul_right (2*n+1+1) h.wide)
 have hc:=az9 hv h.wide (2*n)
 rw[Nat.cast_mul,Nat.cast_ofNat] at hc
 unfold aBV
 rw[show 2*n+2=2*n+1+1 by omega]
 linarith only[hh,h₁,h₂,hc]
end aBd
end aaa.aae
end
end
section
/-! Coefficientwise projection after scalar extension. Projection takes
any extended ideal back into the original ideal. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Extension
variable{L:Type} [Field L][Algebra E L]{R S:MvPolynomial Coord L}
 {W:Submodule L (MvPolynomial Coord L)}{Q:Ideal (MvPolynomial Coord L)}
 {ℓ:L →ₗ[E] E}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
def project(ℓ:L →ₗ[E] E):MvPolynomial Coord L →+ MvPolynomial Coord E where
 toFun R:= .ofCoeff <| Finsupp.mapRange ℓ ℓ.map_zero R.coeff
 map_zero':=by ext a;simp
 map_add' R S:=by ext a;simp
theorem ahR(ℓ:L →ₗ[E] E)(R:MvPolynomial Coord L)(a:Coord →₀ ℕ):
  (project ℓ R).coeff a=ℓ (R.coeff a):=rfl
theorem aBK(ℓ:L →ₗ[E] E)(R:MvPolynomial Coord L)(F:MvPolynomial Coord E):
  project ℓ (R*ρ F)=project ℓ R*F:=by
 ext a
 rw[ahR,coeff_mul,coeff_mul,map_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[ahR,coeff_map,mul_comm,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
theorem aBL(ℓ:L →ₗ[E] E)(t:L)(F:MvPolynomial Coord E):
  project ℓ (t•ρ F)=ℓ t•F:=by
 ext a
 rw[ahR,coeff_smul,coeff_smul,coeff_map,smul_eq_mul,mul_comm,
  ←Algebra.smul_def,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
theorem aBJ(ℓ:L →ₗ[E] E)(hR:R∈P.map ρ):
  project ℓ R∈P:=by
 have h:∀T:MvPolynomial Coord L,project ℓ (T*R)∈P:=by
  refine Submodule.span_induction (hx:=hR)
   (p:=fun R _=> ∀T,project ℓ (T*R)∈P) ?_ ?_ ?_ ?_
  · rintro _ ⟨F,hF,rfl⟩ T
    rw[aBK]
    exact Ideal.mul_mem_left _ _ hF
  · intro T
    rw[mul_zero,map_zero]
    exact P.zero_mem
  · intro R S _ _ hR hS T
    rw[mul_add,map_add]
    exact P.add_mem (hR T) (hS T)
  · intro T R _ hR S
    rw[smul_eq_mul,←mul_assoc]
    exact hR _
 simpa using h 1
theorem contract:
  (P.map ρ).comap ρ=P:=by
 refine le_antisymm ?_ Ideal.le_comap_map
 intro F hF
 obtain⟨ℓ,hℓ⟩:=Module.Projective.exists_dual_eq_one E (one_ne_zero (α:=L))
 have hh:=aBJ ℓ (P:=P) (R:=ρ F) hF
 have he:=aBL ℓ 1 F
 rw[one_smul,hℓ,one_smul] at he
 rwa[he] at hh
end Extension
end aaa
end
end
section
/-! An independent list of residue classes remains independent over
the larger field. The rank comparison applies to any smaller extended ideal. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Extension
variable{L:Type} [Field L][Algebra E L]{R S:MvPolynomial Coord L}
 {W:Submodule L (MvPolynomial Coord L)}{Q:Ideal (MvPolynomial Coord L)}
 {ℓ:L →ₗ[E] E}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
variable{ι:Type} [Fintype ι]{p:ι→MvPolynomial Coord E}
theorem independent(hQ:Q≤P.map ρ)
  (hp:LinearIndependent E (fun i=>Ideal.Quotient.mk P (p i))):
  LinearIndependent L (fun i=>Ideal.Quotient.mk Q (ρ (p i))):=by
 rw[Fintype.linearIndependent_iff] at hp ⊢
 intro c hc i
 by_contra hn
 obtain⟨ℓ,hℓ⟩:=Module.Projective.exists_dual_ne_zero E hn
 apply hℓ
 refine hp (fun i=>ℓ (c i)) ?_ i
 have hh:(∑i,c i•ρ (p i))∈Q:=by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ L Q (∑i,c i•ρ (p i))=_
  rw[map_sum]
  simp_rw [map_smul]
  exact hc
 have he:=aBJ ℓ (hQ hh)
 rw[map_sum] at he
 simp_rw [aBL] at he
 have hz:Ideal.Quotient.mkₐ E P (∑i,ℓ (c i)•p i)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr he
 rw[map_sum] at hz
 simp_rw [map_smul] at hz
 exact hz
theorem rank[FiniteDimensional E V][FiniteDimensional L W]
  (hQ:Q≤P.map ρ)(hv:∀f∈V,ρ f∈W):
  Box.aBu P V≤Box.aBu Q W:=by
 let D:=V.map (Ideal.Quotient.mkₐ E P).toLinearMap
 let b:=Module.finBasis E D
 have hm (i:Fin (finrank E D)):
   ∃p∈V,Ideal.Quotient.mk P p=(b i).val:=(b i).property
 choose p hp he using hm
 have hi:LinearIndependent E (fun i=>Ideal.Quotient.mk P (p i)):=by
  simp_rw [he]
  exact b.linearIndependent.map' D.subtype (LinearMap.ker_eq_bot.mpr D.subtype_injective)
 have hj:=independent hQ hi
 have hs:Submodule.span L (Set.range (fun i=>Ideal.Quotient.mk Q (ρ (p i)))) ≤
   W.map (Ideal.Quotient.mkₐ L Q).toLinearMap:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact⟨_,hv _ (hp i),rfl⟩
 have h:=Submodule.finrank_mono hs
 rw[finrank_span_eq_card hj,Fintype.card_fin] at h
 exact h
theorem frame(B:Box Coord)(hF:F∈B.frame E a b):ρ F∈B.frame L a b:=by
 obtain⟨h₁,h₂⟩:=B.azZ.mp hF
 exact B.azZ.mpr ⟨h₁.auA _,h₂.auA _⟩
theorem size_le(B:Box Coord)(hQ:Q≤P.map ρ)(a b:ℕ):
  B.size P a b≤B.size Q a b:=
 rank (V:=B.frame E a b) (W:=B.frame L a b) hQ (fun _ h=>frame _ h)
theorem aB2(w:Coord→ℕ)(F:MvPolynomial Coord E):
  weightedTotalDegree w (ρ F)=weightedTotalDegree w F:=by
 have hs:(ρ F).support=F.support:=by
  ext i
  rw[MvPolynomial.mem_support_iff,MvPolynomial.mem_support_iff,coeff_map]
  exact(map_ne_zero_iff _ (algebraMap E L).injective)
 rw[weightedTotalDegree,hs]
 rfl
theorem aBI(B:Box Coord)(hF:F≠0)(a b:ℕ):
  B.size ((Ideal.span {F}).map ρ) a b=B.size (Ideal.span {F}) a b:=by
 rw[Ideal.map_span,Set.image_singleton]
 have h':ρ F≠0:=fun e=>hF (MvPolynomial.map_injective _ (algebraMap E L).injective
  (e.trans (map_zero ρ).symm))
 by_cases h:a<weightedTotalDegree B.S F∨b<weightedTotalDegree B.T F
 · rw[B.size_zero hF h,B.size_zero h' (by rw[aB2,aB2];exact h)]
 push Not at h
 obtain⟨c,rfl⟩:=Nat.exists_eq_add_of_le h.1
 obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le h.2
 exact Nat.add_right_cancel ((B.aAh h' (aB2 _ _) (aB2 _ _) c d).trans
  (B.aAh hF rfl rfl c d).symm)
end Extension
end aaa
end
end
section
/-! After passing to a separable closure an irreducible equation with
nonzero last partial admits the required chart. Project the bad locus and
then specialize away from its equation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
theorem afh{i:Coord}(hd:pderiv i H≠0):pderiv i H∉Ideal.span {H}:=by
 intro h
 obtain⟨q,hq⟩:=Ideal.mem_span_singleton.mp h
 have hh:H*q≠0:=hq ▸ hd
 have he:=aBF i hd
 rw[hq,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at he
 omega
theorem aBt(hp:Prime H):dim (Ideal.span {H})=3:=by
 have h:=natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
  (Ideal.isPrime_span_singleton_of_prime hp).ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at h
 exact Nat.succ.inj h
namespace Projection
variable{x:Coord→E}
theorem aBM(hp:Prime H)(hd:pderiv 3 H≠0):
  ∃f:MvPolynomial (Fin 3) E,lower E f≠0 ∧
   lower E f∈Ideal.span {H}⊔Ideal.span {pderiv 3 H}:=by
 let I:=Ideal.span {H}⊔Ideal.span {pderiv 3 H}
 have he:dim I≤2:=
  (an4 (Ideal.isPrime_span_singleton_of_prime hp) (afh hd)).trans_eq
   (by rw[aBt hp])
 have h:dim (base I)≤2:=(natDegree_affineHilbertPolynomial_le_of_injective _
  (inclusion_inj I)).trans he
 have hn:base I≠ ⊥ := by
  intro h'
  rw[h',dim,natDegree_affineHilbertPolynomial_bot,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  omega
 obtain⟨f,hf,hf'⟩:∃f∈base I,f≠0:=by
  by_contra! hh
  exact hn (eq_bot_iff.mpr (fun f hf=>Ideal.mem_bot.mpr (hh f hf)))
 exact⟨f,(map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
  hf',hf⟩
theorem aB1(x:Coord→E)(f:MvPolynomial (Fin 3) E):
  acw (eval x) (lower E f)=Polynomial.C (eval x (lower E f)):=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp[lower,apN]
 | add a b ha hb=>rw[map_add,map_add,map_add,map_add,ha,hb]
 | mul_X f i hf=>
  rw[map_mul,map_mul,map_mul,map_mul,hf]
  congr 1
  have hi:i.castSucc≠3:=by fin_cases i<;>decide
  simp[lower,apO,line,hi]
theorem aB0(x:Coord→E)(t:E)(H:MvPolynomial Coord E):
  Polynomial.eval t (acw (eval x) H)=eval (Function.update x 3 t) H:=by
 induction H using MvPolynomial.induction_on with
 | C c=>simp[apN]
 | add a b ha hb=>rw[map_add,Polynomial.eval_add,map_add,ha,hb]
 | mul_X f i hf=>
  rw[map_mul,Polynomial.eval_mul,map_mul,hf]
  by_cases hi:i=3
  · subst i;simp[apO,line]
  simp[apO,line,hi]
theorem aBU[Infinite E][IsSepClosed E](hp:Prime H)(hd:pderiv 3 H≠0):
  ∃x:Coord→E,aAx (Ideal.span {H}) x:=by
 obtain⟨f,hf,hf'⟩:=aBM hp hd
 obtain⟨x,hx⟩:∃x:Coord→E,eval x (lower E f*pderiv 3 H)≠0:=by
  by_contra! h
  exact mul_ne_zero hf hd (MvPolynomial.funext (fun x=>(h x).trans (map_zero _).symm))
 rw[map_mul] at hx
 have h₀:=left_ne_zero_of_mul hx
 have h₁:=right_ne_zero_of_mul hx
 obtain⟨a,ha,b,hb,he⟩:=Submodule.mem_sup.mp hf'
 obtain⟨p,rfl⟩:=Ideal.mem_span_singleton.mp ha
 obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hb
 let g:=acw (eval x) H
 have hd':Polynomial.derivative g≠0:=by
  unfold g
  rw[diff]
  intro h
  exact h₁ (by rw[←recover (eval x) (pderiv 3 H),h,Polynomial.eval_zero])
 have hsep:g.Separable:=by
  let v:=Polynomial.C (eval x (lower E f))⁻¹
  refine⟨v*acw (eval x) p,v*acw (eval x) q,?_⟩
  have h:=congrArg (acw (eval x)) he
  rw[map_add,map_mul,map_mul,aB1,←diff] at h
  unfold g
  rw[mul_assoc,mul_assoc,←mul_add,mul_comm _ (acw (eval x) H),
   mul_comm _ (Polynomial.derivative _),h]
  unfold v
  rw[←map_mul,inv_mul_cancel₀ h₀,map_one]
 have hdg:g.degree≠0:=by
  intro h
  apply hd'
  have hh:g.natDegree=0:=Nat.eq_zero_of_le_zero
   (Polynomial.natDegree_le_iff_degree_le.mpr (by simp[h]))
  rw[Polynomial.eq_C_of_natDegree_eq_zero hh,Polynomial.derivative_C]
 obtain⟨t,ht⟩:=IsSepClosed.exists_root g hdg hsep
 refine⟨Function.update x 3 t,aAN hp ?_ ?_⟩
 · rw[←aB0];exact ht
 rw[←aB0,←diff]
 exact hsep.eval₂_derivative_ne_zero (RingHom.id E) ht
end Projection
end aaa
end
end
section
/-! Graph coefficients at the doubled scale, divided by eight
after multiplying by the threefold factorial. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
variable{E:Type} [Field E]{F H:MvPolynomial Coord E}{G:Graph E}
def aBn(s v:ℚ):=(6*s*v^2-3*v^3)/4
def aBR(s v:ℚ):=(4*s*v^2+(2*v-1)*(4*s*v-3*v^2))/4
namespace aBd
variable(h:aBd B s v)
include h
theorem aBp(hc:G.Component H)(ha:G.a=0):
  coeff (B.aeX E) (Ideal.span {H}) 3*6/8≤aBn s v:=by
 have hf:H∣MvPolynomial.X 3:=by
  have hh:=hc.factor
  rw[Graph.eqn,ha,zero_mul,add_zero] at hh
  exact(hc.prime.dvd_or_dvd hh).resolve_left fun h=>hc.unit (Ideal.mem_span_singleton.mpr h)
 have hx:MvPolynomial.X 3∈B.frame E s v:=by
  rw[B.azZ,h.first,h.second]
  exact⟨abo.var _,abo.var _⟩
 have hl:=((B.ray (aBt hc.prime).le).shift 1).compare (aBW s v 2)
  (Eventually.of_forall (h.aBo (MvPolynomial.X_ne_zero _) hf hx))
 unfold aBn
 linarith only[hl]
theorem aBl(hb:G.Bounded s v)(hv:3≤v):
  G.eqn∈B.frame E (2*s) (2*v-1):=by
 have hs:=h.wide
 have hA:abo (four s) s G.A:=G.lower.azh (abo.acJ hb.ayQ)
  (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
 have hQ:abo (four s) (s+1) G.Q:=G.fixed.azh (abo.acJ hb.ayR)
  (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
 have hA':abo (three v) (v-1) G.A:=G.lower.azh hb.ay3
  (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
 have hQ':abo (three v) (v+2) G.Q:=G.fixed.azh hb.ay4
  (fun i hi=>by fin_cases i<;>first | rfl | contradiction)
 have hx:abo (four s) s (MvPolynomial.X 3:MvPolynomial Coord E):=abo.var 3
 have hx':abo (three v) v (MvPolynomial.X 3:MvPolynomial Coord E):=abo.var 3
 have ha:abo (four s) (s-1) G.a:=hA.pd 2
 have ha':abo (three v) (v-1-2) G.a:=hA'.pd 2
 rw[B.azZ,h.first,h.second]
 exact⟨((hA.mul hx).mono (by omega)).add ((ha.mul hQ).mono (by omega)),
  ((hA'.mul hx').mono (by omega)).add ((ha'.mul hQ').mono (by omega))⟩
theorem aBT(hc:G.Component H)(hb:G.Bounded s v)(hv:3≤v):
  coeff (B.aeX E) (Ideal.span {H}) 3*6/8≤aBR s v:=by
 have hn:G.eqn≠0:=by
  intro he
  apply hc.unit
  rw[←G.azb,he,map_zero];exact Ideal.zero_mem _
 have hh:=((aBW s v 2).sum (aBW s v 1)).sub
  ((aAy.linear.power 3).alo (shell s v*8))
 have hl:=((B.ray (aBt hc.prime).le).shift 1).compare hh
  (Eventually.of_forall (h.aBS (by omega) hn hc.factor (h.aBl hb hv)))
 unfold shell at hl
 unfold aBR
 linarith only[hl]
end aBd
end aaa.aae
end
end
section
/-! A regular graph sample bound using the two explicit numerical
degrees in the last coordinate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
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
namespace Graph
open MvPolynomial
theorem Bounded.high(h:G.Bounded s v₀)(ha:G.a≠0):3≤v₀:=by
 have h₂:(2:Coord)∈G.A.vars:=by
  by_contra hh
  exact ha (pderiv_eq_zero_of_notMem_vars hh)
 obtain⟨x,hx,hx'⟩:=an0 h₂
 obtain⟨y,rfl⟩:=aoo hx'
 have he:=h.ay3 _ hx
 rw[map_add,Finsupp.weight_single,one_smul] at he
 change _+2≤v₀-1 at he
 omega
open aae
theorem aBQ[CharP E 2130706433]
  (hp:afT k d ι n)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hb:G.Bounded s v₀)(hs:s≤19)(hv:v₀≤4)
  (he:∀z∈T,eval (j₀ z) G.law=0)
  (ha:∀z∈T,eval (j₀ z) G.A≠0)
  (hshort:aeU k G.law)
  (h₁:aBn s v₀≤e)
  (h₂:G.a≠0→3≤v₀→aBR s v₀≤e):
  (T.card:ℚ)≤570000000000000*e:=by
 rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
 · have h₀:(v₀:ℚ)≤ s:=by exact_mod_cast hb.wide
   have hn:0≤e:=le_trans (by
    unfold aBn
    linarith only[mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
     (show(0:ℚ)≤(v₀:ℚ)^3 by positivity)]) h₁
   rw[ht,card_empty,Nat.cast_zero]
   positivity
 have hd:∀y∈T,eval (G.point (j₀ y)) G.A≠0:=by
  intro y hy
  rw[G.keep G.lower];exact ha y hy
 obtain⟨R,hR⟩:=component (G.ayW (he _ hz)) (hd _ hz)
 let B₀:=an9 s v₀ hb.pos hb.wide
 have hh:aBd B₀ s v₀:=⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
 have hc:azl k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R:=
  ⟨hp,G.jet hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
   fun y hy=>G.regular (hj.aeW _ hy) (he _ hy) (ha _ hy),
   fun y hy=>hR.agI (G.ayW (he _ hy)) (hd _ hy),hR,hshort⟩
 have hl:coeff (B₀.aeX E) (Ideal.span {R}) 3*6/8≤e:=by
  by_cases hx:G.a=0
  · exact(hh.aBp hR hx).trans h₁
  exact(hh.aBT hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
 linarith only[hc.count,hl]
end Graph
end aaa
end
end
section
/-! A scalar law of index below six is a linear graph in the last coordinate. -/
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
theorem acA(h:abo Fin.val i.val Q):active Q i:=by
 intro j hj
 obtain⟨x,hx,hx'⟩:=an0 hj
 obtain⟨y,rfl⟩:=aoo hx'
 have he:=h _ hx
 rw[map_add,Finsupp.weight_single,one_smul] at he
 exact(Nat.le_add_left ..).trans he
theorem aBw(h:abo Fin.val 5 Q)(hd:pderiv 3 Q=0):active Q 2:=by
 intro i hi
 by_contra hn
 have h₃:i=3:=by fin_cases i<;>first | rfl | contradiction
 subst i
 obtain⟨x,hx,hx'⟩:=an0 hi
 obtain⟨y,rfl⟩:=aoo hx'
 have he:=h _ hx
 rw[map_add,Finsupp.weight_single,one_smul] at he
 have hh:Fin.val=three 3:=by
  ext i
  fin_cases i<;>rfl
 rw[hh,aoL] at he
 change _+3≤5 at he
 have ht:y 3=0:=by omega
 apply mem_support_iff.mp hx
 have hc:=congrArg (fun f:MvPolynomial Coord E=>f.coeff y) hd
 simp[coeff_pderiv,ht] at hc
 exact hc
theorem aBs(h:Law Q 3 b (v+2))(hv:0<v)(hv':v≤3)
  (hs:v≤ s)(hb:b≤ s+1):
  ∃G:Graph E,G.law=Q∧G.Bounded s v:=by
 let A:=pderiv 3 Q
 let C₀:=Q-A*MvPolynomial.X 3
 have hi:abo Fin.val (v-1) A:=by
  have h':=h.index.pd 3
  change abo Fin.val (v+2-3) A at h'
  exact h'.mono (by omega)
 have hA:active A 2:=acA (hi.mono (show v-1≤2 by omega))
 have hA':active (pderiv 2 A) 0:=acA ((hi.pd 2).mono (show v-1-2≤0 by omega))
 have he:abo Fin.val (v+2) C₀:=
  h.index.sub ((hi.mul (abo.var 3)).mono (show v-1+3≤v+2 by omega))
 have hd:active C₀ 2:=aBw (he.mono (by omega)) (by
  rw[show C₀=Q-A*MvPolynomial.X 3 from rfl,map_sub,pderiv_mul,hA.silent Dp]
  simp[A])
 have ho:A.totalDegree≤ s:=
  acP (((abo.acJ h.agv).pd 3).mono (show b-1≤ s by omega))
 have hc:C₀.totalDegree≤ s+1:=
  acP (((abo.acJ h.agv).mono hb).sub
   ((abo.acJ ho).mul (abo.var 3)))
 let G:Graph E:=⟨A,C₀,hA,hd,hA'⟩
 exact⟨G,add_sub_cancel _ _,hv,hs,ho,hc,hi,he⟩
end aaa
end
end
section
/-! A rational smooth point after any field extension suffices for
the product bound in the original coordinate ring. No smooth sample is required. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Extension
variable{L:Type} [Field L][Algebra E L]{R S:MvPolynomial Coord L}
 {W:Submodule L (MvPolynomial Coord L)}{Q:Ideal (MvPolynomial Coord L)}
 {ℓ:L →ₗ[E] E}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
variable{B:Box Coord}{x:Coord→ L}
open Box
theorem ai0(h:Standard B)(hF:F≠0)
  (hx:aAx ((Ideal.span {F}).map ρ) x)
  (hV:V≤B.frame E a b)
  (hg:0<aBu (Ideal.span {F}) V)(hn:0<n)(m:ℕ):
  27*(B.aBA (Ideal.span {F}) m)^2*aBu (Ideal.span {F}) V*(n:ℚ)^3 ≤
   (B.arh (Ideal.span {F}) (n*(a+3)) (n*(b+3)) (m+1) +
    B.arh (Ideal.span {F}) B.a B.b m -
    B.aBA (Ideal.span {F}⊔generated (B.augment V a b)^n) (m+1))^3:=by
 let W:=B.frame L a b⊓((generated V).map ρ).restrictScalars L
 have hW:W≤B.frame L a b:=inf_le_left
 have _:=Submodule.finiteDimensional_of_le hV
 have _:=Submodule.finiteDimensional_of_le hW
 have hh:=rank (P:=Ideal.span {F}) (Q:=(Ideal.span {F}).map ρ)
  (V:=V) (W:=W) le_rfl (fun _ hv=>
   ⟨frame B (hV hv),Ideal.mem_map_of_mem _ (Ideal.subset_span hv)⟩)
 have hk:generated (B.augment W a b)≤(generated (B.augment V a b)).map ρ:=by
  have h₀:generated V≤generated (B.augment V a b):=
   Ideal.span_mono (h.includes hV)
  have h₁:generated W≤(generated V).map ρ:=
   Ideal.span_le.mpr (fun _ hp=>hp.2)
  have h₂:generated (B.augment W a b)≤generated W:=
   Ideal.span_le.mpr (fun _ hp=>hp.2)
  exact h₂.trans (h₁.trans (Ideal.map_mono h₀))
 have hi:(Ideal.span {F}).map ρ⊔generated (B.augment W a b)^n ≤
   (Ideal.span {F}⊔generated (B.augment V a b)^n).map ρ:=by
  rw[Ideal.map_sup,Ideal.map_pow]
  exact sup_le_sup_left (Ideal.pow_right_mono hk _) _
 have hs:=size_le B hi (B.a*(m+1)) (B.b*(m+1))
 have h₃:=h.ai0 hx hW (hg.trans_le hh) hn m
 simp only[aBA,arh,aBI B hF] at h₃
 refine le_trans ?_ (h₃.trans ((Odd.pow_le_pow (by decide:Odd 3)).mpr
  (sub_le_sub_left (Nat.cast_le.mpr hs) _)))
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity)) (by positivity)
end Extension
structure Accessible(P:Ideal (MvPolynomial Coord E)):Prop where
 prime:P.IsPrime
 principal:∃F≠0,P=Ideal.span {F}
 point:∃(L:Type) (_:Field L) (_:Algebra E L) (x:Coord→ L),
  aAx (P.map (MvPolynomial.map (algebraMap E L))) x
theorem Accessible.ai0{B:Box Coord}
  (hx:Accessible P)(h:B.Standard)(hV:V≤B.frame E a b)
  (hg:0<Box.aBu P V)(hn:0<n)(m:ℕ):
  27*(B.aBA P m)^2*Box.aBu P V*(n:ℚ)^3 ≤
   (B.arh P (n*(a+3)) (n*(b+3)) (m+1) +
    B.arh P B.a B.b m -
    B.aBA (P⊔generated (B.augment V a b)^n) (m+1))^3:=by
 obtain⟨F,hF,rfl⟩:=hx.principal
 obtain⟨L,hL,hE,x,hx⟩:=hx.point
 exact Extension.ai0 h hF hx hV hg hn m
end aaa
end
end
section
/-! Separation of uniform fixed charges and variable moving charges.
The two weights are arbitrary positive integral rescalings, so that
we can optimize over all rational thresholds later. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}
variable{A C K W:Ideal (MvPolynomial σ E)}{f:MvPolynomial σ E}{m n r:ℕ}
 {V:Submodule E (MvPolynomial σ E)}
theorem aeR.scale(h:aeR B I T u w d b)(r:ℕ):
  aeR B I T u (fun z=>r*w z) d (r*b):=by
 intro P hi hp hd
 rw[api,mul_assoc]
 exact amn (h P hi hp hd) r
theorem aeR.weight(h:aeR B I T u w d b)(hw:∀z∈T,v z≤w z):
  aeR B I T u v d b:=
 fun P hi hp hd=>af5 (h P hi hp hd) (aBv hw) le_rfl
namespace azm
variable(p:azm P V d)
theorem agK(hd:0<d)(h:aeR B P T u w d c)(hc:0≤c)
  [Infinite E]:
  Cap (load p.support T u w) d (c*coeff B p.fixed d):=by
 refine aeR.fixed (h.restrict (le_sup_left.trans le_sup_left)) hc hd p.azC p.order
  (p.azn.trans le_sup_left) ?_
 intro I hi hp he hk
 have hg:p.g^p.m∈I:=hi (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
 exact p.azp B hk hp he (hp.mem_of_pow_mem _ hg)
theorem residual(hd:1<d)(h:aeR B P T u (fun _=>1) (d-1) b)
  (hb:0≤b)(hc:anJ B p.g c)(hv:∀z∈T,p.g∈P⊔afE (u z) (v z)):
  aeR B p.agu T u v d (b*c):=by
 intro I hi hp he
 have hP:P≤I:=le_sup_left.trans (Ideal.le_colon.trans hi)
 simpa only[one_mul] using h.cut hb hd hP hp he (p.azp B hi hp he) hc
  (fun z hz=>sup_le_sup_right hP _ (hv z hz))
theorem charge[Infinite E]{a:ℚ}{q r:ℕ}
  (hd:1<d)(hs:aeR B P T u (fun _=>1) d a)
  (ht:aeR B P T u (fun _=>1) (d-1) b)
  (ha:0≤a)(hb:0≤b)(hc:0≤c)(hG:anJ B p.g c)
  (hv:∀z∈T,p.g∈P⊔afE (u z) (v z))
  (hw:∀z∈T,w z≤q)(hw':∀z∈T,w z≤r*v z):
  Cap (load p.first T u w) d (q*a*coeff B p.fixed d+r*(b*c)*coeff B p.agu d):=by
 have h₁:=p.agK (by omega) ((hs.scale q).weight (v:=w) (by simpa using hw)) (by positivity)
 have h₂:=(((p.residual hd ht hb hG hv).scale r).weight hw').all
  (by positivity) (by omega) p.azB
 exact Cap.plus (aol (p.g^p.m)) h₁ h₂ le_rfl
theorem parent[Infinite E]{a:ℚ}{q r:ℕ}
  (hd:1<d)(hs:aeR B P T u (fun _=>1) d a)
  (ht:aeR B P T u (fun _=>1) (d-1) b)
  (ha:0≤a)(hb:0≤b)(hc:0≤c)(hG:anJ B p.g c)
  (hv:∀F∈V,∀z∈T,F∈P⊔afE (u z) (v z))
  (hw:∀z∈T,w z≤q)(hw':∀z∈T,w z≤r*v z):
  Cap (load P T u (fun z=>w z*v z)) (d+1)
   ((q*a*coeff B p.fixed d+r*(b*c)*coeff B p.agu d)/((d+1:ℕ):ℚ)):=by
 refine aoj (hv _ p.azH) (by omega)
  (p.charge hd hs ht ha hb hc hG (hv _ p.azU) hw hw') ?_
 rw[mul_div_cancel₀ _ (by positivity)]
end azm
end aaa
end
end
section
/-! The cubic section deficit. One comparison takes the coefficient
of the tile parameter, the next the coefficient of the power parameter. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Box
variable{B:Box Coord}{x:Coord→E}{s t:ℕ}
open BM
variable{M R:ℚ}{p:azm P (B.augment V a b) 2}
theorem Standard.aBx(h:Standard B)(hx:Accessible P)
  (hP:dim P=3)(hV:V≤B.frame E a b)
  (hg:0<aBu P V)
  (hm:Mixed B P (a+3) (b+3) M)(hr:Mixed B P B.a B.b R)
  (hn:0<n)(hi:dim (P⊔generated (B.augment V a b)^n)≤2):
  27*(coeff (B.aeX E) P 3)^2*aBu P V*(n:ℚ)^3 ≤
   ((n:ℚ)*M+R-coeff (B.aeX E) (P⊔generated (B.augment V a b)^n) 2)^3:=by
 have h₁:=(((((B.ray hP.le).power 2).alo 27).scale (aBu P V)).scale ((n:ℚ)^3))
 have h₂:=hr 1
 rw[one_mul,one_mul,Nat.cast_one,one_mul] at h₂
 have h₃:=((((hm n).shift 1).sum h₂).sub ((B.ray hi).shift 1)).power 3
 exact h₁.compare h₃ (Eventually.of_forall (hx.ai0 h hV hg hn))
theorem Standard.aBj(h:Standard B)(hx:Accessible P)
  (hP:dim P=3)(hV:V≤B.frame E a b)
  (hg:0<aBu P V)
  (hm:Mixed B P (a+3) (b+3) M)(hr:Mixed B P B.a B.b R)
  (p:azm P (B.augment V a b) 2):
  27*(coeff (B.aeX E) P 3)^2*aBu P V ≤
   (M-coeff (B.aeX E) p.fixed 2)^3:=by
 let N:=p.m+1
 let D:=27*(coeff (B.aeX E) P 3)^2*aBu P V
 let Z₀:=coeff (B.aeX E) p.fixed 2
 have h₀ (j:ℕ):D*((j:ℚ)+N)^3≤((M-Z₀)*(j:ℚ)+(M*N+R))^3:=by
  let n:=N+j
  have hn:0<n:=by unfold n N;omega
  have h₁:p.f^n∉P:=fun h'=>p.proper (hx.prime.mem_of_pow_mem _ h')
  have h₂:P⊔Ideal.span {p.f^n}≤P⊔generated (B.augment V a b)^n:=
   sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.pow_mem_pow (Ideal.subset_span p.azH) _)) _
  have h₃:=(natDegree_affineHilbertPolynomial_le_of_le h₂).trans
   ((an4 hx.prime h₁).trans_eq (show dim P-1=2 by omega))
  have h₄:=p.ai0 (B.aeX E) hx.prime hP j
  have he:(j:ℚ)+N=(n:ℚ):=by rw[←Nat.cast_add,add_comm j N]
  rw[he]
  refine(h.aBx hx hP hV hg hm hr hn h₃).trans
   ((Odd.pow_le_pow (by decide:Odd 3)).mpr ?_)
  rw[←he]
  unfold Z₀
  change (j:ℚ)*coeff (B.aeX E) p.fixed 2 ≤
   coeff (B.aeX E) (P⊔generated (B.augment V a b)^n) 2 at h₄
  linarith only[h₄]
 have h₅:=((aAy.line 1 (N:ℚ)).power 3).alo D
 have h₆:=(aAy.line (M-Z₀) (M*N+R)).power 3
 simpa only[one_mul,one_pow,mul_one] using
  h₅.compare h₆ (Eventually.of_forall (fun j=>by simpa only[one_mul] using h₀ j))
theorem Standard.total(h:Standard B)
  (hp:P.IsPrime)(hd:dim P=3)
  (hm:Mixed B P (a+3) (b+3) M)(p:azm P (B.augment V a b) 2):
  coeff (B.aeX E) p.fixed 2+coeff (B.aeX E) p.agu 2≤M:=
 p.total.trans (hm.agx hp hd p.proper p.azH.1)
end Box
end aaa
end
end
section
/-! Integral weights truncate each sample's contact order. Optimizing
with a rational threshold incurs the exact square-root allowance. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Filter Finset
variable{a b c t:ℚ}{d e m n k:ℕ}{f g h:ℕ→ℚ}
variable{ι:Type}{S:Finset ι}{u v:ι→ℕ}{A B ε:ℚ}
theorem aBh(q r t l:ℕ):
  4*r*q*((t*l:ℕ):ℚ)≤4*r*((min q (r*t)*t*l:ℕ):ℚ)+(q:ℚ)^2*l:=by
 by_cases h:q≤r*t
 · rw[min_eq_left h]
   push_cast
   nlinarith only[show 0≤(q:ℚ)^2*l by positivity]
 rw[min_eq_right (le_of_not_ge h)]
 push_cast
 nlinarith only[show 0≤((q:ℚ)-2*r*t)^2*l by positivity]
theorem aBi(q r:ℕ):
  4*r*q*((∑i∈S,v i*u i:ℕ):ℚ) ≤
   4*r*((∑i∈S,min q (r*v i)*v i*u i:ℕ):ℚ)+(q:ℚ)^2*((∑i∈S,u i:ℕ):ℚ):=by
 rw[Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun i _=>aBh q r _ _
theorem aBg{N:ℕ}(hN:0<N)(hε:0<ε):
  ∃q r:ℕ,0<q∧0<r∧(q:ℚ)*N=2*r*ε:=by
 have hn:=Rat.num_pos.mpr hε
 have he:(ε.num.natAbs:ℤ)=ε.num:=Int.natAbs_of_nonneg hn.le
 refine⟨2*ε.num.natAbs,ε.den*N,by have hh:=Int.natAbs_pos.mpr hn.ne';omega,
  Nat.mul_pos ε.den_pos hN,?_⟩
 have hc:(ε.num.natAbs:ℚ)=ε*ε.den:=by
  rw[←Int.cast_natCast,he]
  exact((div_eq_iff (by exact_mod_cast ε.den_ne_zero:(ε.den:ℚ)≠0)).mp ε.num_div_den)
 rw[Nat.cast_mul,Nat.cast_mul,hc]
 push_cast
 ring
theorem aBf(hN:0 < ∑i∈S,u i)(hε:0<ε)
  (hB:B*((∑i∈S,u i:ℕ):ℚ)≤ε^2)
  (h:∀q r:ℕ,((∑i∈S,min q (r*v i)*v i*u i:ℕ):ℚ)≤q*A+r*B):
  ((∑i∈S,v i*u i:ℕ):ℚ)≤A+ε:=by
 let N:=(∑i∈S,u i:ℕ)
 obtain⟨q,r,hq,hr,he⟩:=aBg hN hε
 have h₀:(r:ℚ)*B≤(q:ℚ)*ε/2:=by
  apply le_of_mul_le_mul_right _ (show(0:ℚ)<N by exact_mod_cast hN)
  have hmul:=mul_le_mul_of_nonneg_left hB (show 0≤(r:ℚ) by positivity)
  unfold N
  linarith only[hmul,congrArg (· * ε) he]
 apply le_of_mul_le_mul_left _ (show(0:ℚ)<4*r*q by positivity)
 have h₁:=mul_le_mul_of_nonneg_left ((h q r).trans (add_le_add_right h₀ _))
  (show(0:ℚ)≤4*r by positivity)
 linarith only[aBi (S:=S) (u:=u) (v:=v) q r,h₁,congrArg (· * (q:ℚ)) he]
end aaa
end
end
section
/-! The two-cap section bound with arbitrary local orders and an
exact rational error term. All degrees and prices use the tile embedding. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Box
variable{B:Box Coord}{x:Coord→E}{s t:ℕ}
open BM
variable{J:Type}{T:Finset J}{j:J→ Coord→E}{w v:J→ℕ}
 {A C L M R Y₀ ε:ℚ}
theorem aBr(h:F∈B.frame E a b)
  (hc:0≤C)(ha:(a:ℚ)≤C*B.a)(hb:(b:ℚ)≤C*B.b):
  anJ (B.aeX E) F C:=by
 let l:=C.den
 let k:=C.num.natAbs
 have hl:0<l:=C.den_pos
 have he:(k:ℚ)=l*C:=by
  have he':(C.num.natAbs:ℤ)=C.num:=Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hc)
  unfold k l
  rw[mul_comm,←Int.cast_natCast,he']
  exact((div_eq_iff (by exact_mod_cast C.den_ne_zero:(C.den:ℚ)≠0)).mp C.num_div_den)
 have hh {a b:ℕ} (h:(a:ℚ)≤C*b):l*a≤b*k:=by
  have h':=mul_le_mul_of_nonneg_left h (show 0≤(l:ℚ) by positivity)
  rw[←mul_assoc,←he,mul_comm (k:ℚ)] at h'
  exact_mod_cast h'
 obtain⟨h₁,h₂⟩:=B.azZ.mp h
 exact⟨l,k,hl,B.lift ((h₁.pow l).mono (hh ha)) ((h₂.pow l).mono (hh hb)),he.le⟩
structure aeS(B:Box Coord) (H:MvPolynomial Coord E) (T:Finset J)
  (j:J→ Coord→E)(w:J→ℕ)(A C:ℚ):Prop where
 prime:Prime H
 standard:B.Standard
 orders:∀z∈T,H∈afE (j z) (w z)
 weight:0 < ∑z∈T,w z
 fixed:aeR (B.aeX E) (Ideal.span {H}) T j (fun _=>1) 2 A
 mobile:aeR (B.aeX E) (Ideal.span {H}) T j (fun _=>1) 1 C
 aBq:0≤A
 aBz:0≤C
namespace aeS
variable(h:aeS B H T j w A C)
include h
theorem hp:(Ideal.span {H}).IsPrime:=Ideal.isPrime_span_singleton_of_prime h.prime
theorem dimension:dim (Ideal.span {H})=3:=by
 have hh:=natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.ne_zero h.hp.ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hh
 exact Nat.succ.inj hh
theorem proper(hn:F∉Ideal.span {H})(hF:F∈B.frame E a b)
  (hm:Mixed B (Ideal.span {H}) a b M)
  (hv:∀z∈T,F∈Ideal.span {H}⊔afE (j z) (v z)):
  ((∑z∈T,v z*w z:ℕ):ℚ)≤2*A*M:=by
 have hd:dim (Ideal.span {H}⊔Ideal.span {F})≤2:=
  (an4 h.hp hn).trans_eq (by rw[h.dimension])
 have hc:=h.fixed.bound h.aBq Dp le_sup_left hd
  (mul_le_mul_of_nonneg_left (hm.agx h.hp h.dimension hn hF) h.aBq)
 have hl:=aoj hv (d:=3) (b:=A*M/3) Dp hc
  (by norm_num;linarith)
 have hh:=apR (by simp) h.orders hl
 simp only[one_mul] at hh
 norm_num[Nat.factorial] at hh ⊢
 linarith only[hh]
theorem agu[Infinite E](p:azm (Ideal.span {H}) (B.augment V a b) 2)
  (ht:Mixed B (Ideal.span {H}) (a+3) (b+3) M)
  (hy:M≤Y₀)(hl:0≤L)
  (ha:((a+3:ℕ):ℚ)≤L*B.a)(hb:((b+3:ℕ):ℚ)≤L*B.b)
  (hε:0<ε)(hε':2*(C*L)*Y₀*((∑z∈T,w z:ℕ):ℚ)≤ε^2)
  (hv:∀F∈V,∀z∈T,F∈Ideal.span {H}⊔afE (j z) (v z)):
  ((∑z∈T,v z*w z:ℕ):ℚ)≤2*A*coeff (B.aeX E) p.fixed 2+ε:=by
 have ho:∀F∈B.augment V a b,∀z∈T,F∈Ideal.span {H}⊔afE (j z) (v z):=by
  intro F hF z hz
  have hh:generated V≤Ideal.span {H}⊔afE (j z) (v z):=
   Ideal.span_le.mpr (fun G hG=>hv G hG z hz)
  exact hh hF.2
 refine aBf h.weight hε hε' ?_
 intro q r
 let W:=fun z=>min q (r*v z)
 have hl':=p.parent Dp h.fixed h.mobile h.aBq h.aBz hl
  (aBr p.azU.1 hl ha hb) ho (w:=W) (fun _ _=>min_le_left _ _)
  (fun _ _=>min_le_right _ _)
 have hh:=apR (by simp) h.orders hl'
 have h₀:=amq (B:=B.aeX E) p.azA
 have h₁:=h.standard.total h.hp h.dimension ht p
 have h₂:coeff (B.aeX E) p.agu 2≤Y₀:=(le_add_of_nonneg_left h₀).trans (h₁.trans hy)
 have hc:=h.aBz
 have h₃:=mul_le_mul_of_nonneg_left h₂ (show 0≤(r:ℚ)*(C*L) by positivity)
 unfold W at hh
 norm_num[Nat.factorial] at hh ⊢
 linarith only[hh,h₃]
end aeS
end Box
end aaa
end
end
section
/-! A bound for a space of sections of a smoothable hypersurface,
using the fixed and moving bounds simultaneously. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Box
variable{B:Box Coord}{x:Coord→E}{s t:ℕ}
open BM
end Box
theorem Accessible.of_map{L:Type} [Field L][Infinite L][Algebra E L][IsSepClosed L]
  (hp:Prime H)(hL:Prime (MvPolynomial.map (algebraMap E L) H))
  (hd:pderiv 3 H≠0):Accessible (Ideal.span {H}):=by
 have hd':pderiv 3 (MvPolynomial.map (algebraMap E L) H)≠0:=by
  rw[pderiv_map]
  exact(map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hd
 obtain⟨x,hx⟩:=Projection.aBU hL hd'
 refine⟨Ideal.isPrime_span_singleton_of_prime hp,⟨H,hp.ne_zero,rfl⟩,L,inferInstance,inferInstance,x,?_⟩
 rw[Ideal.map_span,Set.image_singleton]
 exact hx
namespace Box
variable{B:Box Coord}{J:Type}{T:Finset J}{j:J→ Coord→E}{w v:J→ℕ}
 {A C L M R Y₀ ε:ℚ}
theorem aBN(h:0<aBu P V):∃F∈V,F∉P:=by
 by_contra! h₀
 have hh:V.map (Ideal.Quotient.mkₐ E P).toLinearMap= ⊥ := by
  apply eq_bot_iff.mpr
  rintro x ⟨F,hF,rfl⟩
  exact(Submodule.mem_bot _).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (h₀ _ hF))
 rw[aBu,hh,finrank_bot] at h
 exact lt_irrefl _ h
namespace aeS
variable(h:aeS B H T j w A C)
include h
theorem bound[Infinite E](hx:Accessible (Ideal.span {H}))
  (hV:V≤B.frame E a b)
  (ht:Mixed B (Ideal.span {H}) (a+3) (b+3) M)
  (hr:Mixed B (Ideal.span {H}) B.a B.b R)
  (hy:M≤Y₀)(hl:0≤L)
  (ha:((a+3:ℕ):ℚ)≤L*B.a)(hb:((b+3:ℕ):ℚ)≤L*B.b)
  (hε:0<ε)(hε':2*(C*L)*Y₀*((∑z∈T,w z:ℕ):ℚ)≤ε^2)
  (hv:∀F∈V,∀z∈T,F∈Ideal.span {H}⊔afE (j z) (v z)):
  27*(coeff (B.aeX E) (Ideal.span {H}) 3)^2*aBu (Ideal.span {H}) V*(2*A)^3 ≤
   (max 0 (2*A*M+ε-((∑z∈T,v z*w z:ℕ):ℚ)))^3:=by
 rcases (Nat.eq_zero_or_pos (aBu (Ideal.span {H}) V)) with hz|hg
 · rw[hz,Nat.cast_zero,mul_zero,zero_mul]
   exact pow_nonneg (le_max_left ..) _
 obtain⟨F,hF,hn⟩:=aBN hg
 obtain⟨p⟩:=azm.azF (d:=2) (V:=B.augment V a b)
  h.hp h.dimension ⟨F,h.standard.includes hV hF,hn⟩
 have h₀:=h.standard.aBj hx h.dimension hV hg ht hr p
 have h₁:=h.agu p ht hy hl ha hb hε hε' hv
 have h₂:=h.aBq
 refine(mul_le_mul_of_nonneg_right h₀ (show 0≤(2*A)^3 by positivity)).trans ?_
 rw[←mul_pow]
 exact(Odd.pow_le_pow (by decide:Odd 3)).mpr (le_max_of_le_right (by linarith only[h₁]))
end aeS
end Box
end aaa
end
end
section
/-! Multiplicity beyond the first condition is charged to the
last partial derivative. Its two costs are smaller by one and three. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter Module abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {a b c d e n m l:ℕ}{F G H:MvPolynomial Coord E}
 {u v:MvPolynomial Coord E ⧸ P}
 {V:Submodule E (MvPolynomial Coord E)}
 {U D:Submodule E (MvPolynomial Coord E ⧸ P)}
namespace Box
variable{B:Box Coord}{x:Coord→E}{s t:ℕ}
open BM
variable{J:Type}{T:Finset J}{j:J→ Coord→E}{w:J→ℕ}
 {A C M:ℚ}
theorem aBk(i:Coord)(hh:H∈afE x n):
  pderiv i H∈afE x (n-1):=by
 cases n with
 | zero=>exact aku.mpr (fun _ h=>by omega)
 | succ n=>exact aBG i hh
theorem aBZ(w:J→ℕ)(T:Finset J):
  (2:ℚ)*((∑z∈T,w z:ℕ):ℚ)≤2*T.card+((∑z∈T,(w z-1)*w z:ℕ):ℚ):=by
 have h (n:ℕ):2*n≤2+(n-1)*n:=by
  rcases n with _|n
  · decide
  rw[Nat.add_sub_cancel]
  nlinarith only[Nat.le_mul_self n]
 have h':=sum_le_sum (s:=T) (fun z _=>h (w z))
 rw[←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 2] at h'
 exact_mod_cast h'
namespace aeS
variable(h:aeS B H T j w A C)
include h
theorem singular(hd:pderiv 3 H≠0)(hf:H∈B.frame E a b)
  (hm:Mixed B (Ideal.span {H}) (a-1) (b-3) M):
  ((∑z∈T,(w z-1)*w z:ℕ):ℚ)≤2*A*M:=by
 apply h.proper (afh hd) _ hm (v:=fun z=>w z-1)
  (fun z hz=>Ideal.mem_sup_right (aBk 3 (h.orders z hz)))
 obtain⟨h₁,h₂⟩:=B.azZ.mp hf
 refine B.azZ.mpr ⟨?_,?_⟩
 · simpa[h.standard.first] using h₁.pd 3
 simpa[h.standard.second] using h₂.pd 3
theorem total(hd:pderiv 3 H≠0)(hf:H∈B.frame E a b)
  (hm:Mixed B (Ideal.span {H}) (a-1) (b-3) M):
  ((∑z∈T,w z:ℕ):ℚ)≤T.card+A*M:=by
 linarith only[aBZ w T,h.singular hd hf hm]
end aeS
end Box
end aaa
end
end
section
/-! Exact counting formula for the scalar box. Its terms of degrees
four, three and two are independent of the residue class. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem aBH(a b:ℚ)(r:ℕ)(h:r<6):
  aos (a+1) (b+3) ((r+3)%6)=tri (a+1) (b+3) ((r+3)%2:ℕ)+aos a b r:=by
 obtain⟨h₁,h₂,h₃⟩:=coefficients r h
 unfold aos tri quartic
 linear_combination (a/864)*h₁+(b/864)*h₂+(1/864)*h₃
theorem aBP(h:b≤a):
  (raw 1 3 a b:ℚ)=aos a b (b%6):=by
 induction b using Nat.strong_induction_on generalizing a with
 | ind b ih=>
  by_cases hb:b<3
  · rw[aAa hb,slice_eq h]
    interval_cases b<;>norm_num[tri,aos,quartic,azu,azv,azw]<;>ring
  obtain⟨b,rfl⟩:∃t,b=t+3:=⟨b-3,by omega⟩
  obtain⟨a,rfl⟩:∃t,a=t+1:=⟨a-1,by omega⟩
  rw[aAb Dp,Nat.cast_add,slice_eq h,ih b (by omega) (by omega)]
  rw[show(b+3)%6=(b%6+3)%6 by omega,show(b+3)%2=(b%6+3)%2 by omega]
  push_cast
  exact(aBH a b (b%6) (by omega)).symm
theorem standard(hv:0<v)(hs:6*v≤ s):(aox s v hv hs).Standard:=by
 refine⟨?_,?_,show 3≤ s by omega,show 3≤6*v by omega⟩<;>ext i<;>fin_cases i<;>rfl
theorem aBX(h:B.Standard):B.S=four 1:=by
 rw[h.first]
 ext i
 fin_cases i<;>rfl
theorem aBY(h:B.Standard):B.T=three 3:=by
 rw[h.second]
 ext i
 fin_cases i<;>rfl
theorem count(hb:B.Standard)(h:b≤a):
  (B.count a b:ℚ)=aos a b (b%6):=by
 rw[azx (aBX hb) (aBY hb) Dp,aBP h]
end aaa.aae
end
end
section
/-! Coefficients of a translated ray and the leading two
coefficients after quotient by one equation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def volume(s v b u:ℚ):=((6*b-11*u)*v+18*u*s)*v^2/36
def mixed(s v b u a w:ℚ):=((6*u*a+6*w*b-11*u*w)*v+12*u*w*s)*v/36
def aBE(s v:ℚ):=(24*s*v^3-11*v^4)/864
def aBD(s v a w:ℚ):=(24*a*v^3+72*s*v^2*w+252*s*v^2-44*v^3*w-94*v^3)/864
def aBC(s v a w:ℚ):=
 (72*a*v^2*w+252*a*v^2+72*s*v*w^2+504*s*v*w+792*s*v-66*v^2*w^2-282*v^2*w-132*v^2)/864
def aBB(s v a w:ℚ)(r:ℕ):=
 (72*a*v*w^2+504*a*v*w+792*a*v+24*s*w^3+252*s*w^2+792*s*w-44*v*w^3-282*v*w^2-264*v*w
  +s*azu r+v*azv r)/864
def part(s v b u:ℚ):=aBC s v 0 0-aBC s v (-b) (-u)
theorem expand(s v a w n:ℚ)(r:ℕ):
  aos (s*n+a) (v*n+w) r =
   aBE s v*n^4+aBD s v a w*n^3+aBC s v a w*n^2+
    aBB s v a w r*n+aos a w r:=by
 unfold aBE aBD aBC aBB aos quartic
 ring
theorem arP(s v b u a w:ℚ):
  aBD s v a w-aBD s v (a-b) (w-u)=volume s v b u/6:=by
 unfold aBD volume
 ring
theorem second(s v b u a w:ℚ):
  aBC s v a w-aBC s v (a-b) (w-u) =
   mixed s v b u a w/2+part s v b u:=by
 unfold part mixed aBC
 ring
theorem aBm(s v b u a w n:ℚ)(r t:ℕ):
  aos (s*n+a) (v*n+w) r-aos (s*n+a-b) (v*n+w-u) t =
   (volume s v b u/6)*n^3+(mixed s v b u a w/2+part s v b u)*n^2 +
   ((aBB s v a w r-aBB s v (a-b) (w-u) t)*n+
    (aos a w r-aos (a-b) (w-u) t)):=by
 rw[add_sub_assoc,add_sub_assoc,expand,expand,←arP s v b u a w,←second]
 ring
end aaa.aae
end
end
section
/-! The eventual two leading coefficients of a translated box
and the effect of a displacement on the quadratic term. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def Cubic(f:ℕ→ℚ)(a b:ℚ):Prop:=
 ∃c d:ℚ, ∀ᶠ n:ℕ in atTop,
  f n=a*(n:ℚ)^3+b*(n:ℚ)^2+(c*n+d)
theorem Cubic.leading{f:ℕ→ℚ}{a b:ℚ}(h:Cubic f a b):aAy f 3 a:=by
 obtain⟨c,d,h⟩:=h
 have h₂:=((aAy.linear.power 2).alo b).sum ((aAy.line c d).pad (by decide:1<2))
 have h₃:=((aAy.linear.power 3).alo a).sum (h₂.pad (by decide:2<3))
 simp only[one_pow,mul_one,add_zero] at h₃
 refine h₃.replace ?_
 filter_upwards [h] with n hn
 rw[hn,add_assoc]
theorem Cubic.diff{f g:ℕ→ℚ}{a b c:ℚ}(h:Cubic f a b)(h':Cubic g a c):
  aAy (fun n=>f n-g n) 2 (b-c):=by
 obtain⟨p,q,h⟩:=h
 obtain⟨r,s,h'⟩:=h'
 have h₂:=((aAy.linear.power 2).alo (b-c)).sum
  ((aAy.line (p-r) (q-s)).pad (by decide:1<2))
 simp only[one_pow,mul_one,add_zero] at h₂
 refine h₂.replace ?_
 filter_upwards [h,h'] with n hn hn'
 rw[hn,hn']
 ring
theorem sub_mod(hk:6∣k)(hu:u≤k+w):(k+w-u)%6=(w+5*u)%6:=by
 have h₀:k%6=0:=Nat.mod_eq_zero_of_dvd hk
 have h₁:k+w-u+6*u=k+(w+5*u):=by omega
 rw[←Nat.add_mul_mod_self_left (k+w-u) 6 u,h₁,Nat.add_mod,h₀,zero_add,Nat.mod_mod]
structure Room(B:Box Coord):Prop extends B.Standard where
 flat:B.b<B.a
 even:6∣B.b
theorem Room.fit(hr:Room B)(w b u:ℕ):
  ∀ᶠ n:ℕ in atTop,b≤B.a*n∧u≤B.b*n∧B.b*n+w+b≤B.a*n:=by
 filter_upwards [eventually_ge_atTop (w+b+u)] with n hn
 have hv:=Nat.mul_le_mul_right n (show 1≤B.b from le_trans Dp hr.vertical)
 have hs:=Nat.mul_le_mul_right n hr.flat
 rw[one_mul] at hv
 change (B.b+1)*n≤B.a*n at hs
 rw[add_mul,one_mul] at hs
 omega
end aaa.aae
end
end
end
