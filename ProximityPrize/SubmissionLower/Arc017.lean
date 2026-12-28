import ProximityPrize.SubmissionLower.Arc016
import Mathlib.FieldTheory.IsSepClosed

set_option linter.all false
set_option Elab.async false

section UnitArc017
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterMixed71 -/
section
/-! The mixed section inequality, its finite product counterpart,
and the exact Hilbert coefficient of the quotient along the tile ray. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {a b c d e n m l : ℕ} {F G H : MvPolynomial Coord E}
  {u v : MvPolynomial Coord E ⧸ P}
  {V : Submodule E (MvPolynomial Coord E)}
  {U D : Submodule E (MvPolynomial Coord E ⧸ P)}

namespace Box
variable {B : Box Coord} {x : Coord → E} {s t : ℕ}
open BM

def rise (B : Box Coord) (P : Ideal (MvPolynomial Coord E)) (a b m : ℕ) : ℚ :=
  (B.size P (B.a*m+a) (B.b*m+b):ℚ) - B.size P (B.a*m) (B.b*m)

def Mixed (B : Box Coord) (P : Ideal (MvPolynomial Coord E)) (a b : ℕ) (M : ℚ) :=
  ∀ n : ℕ, Peak (B.rise P (n*a) (n*b)) 2 (n*M)

def onRay (B : Box Coord) (P : Ideal (MvPolynomial Coord E)) (m : ℕ) : ℚ :=
  (B.size P (B.a*m) (B.b*m):ℚ)

theorem ray (B : Box Coord) (h : dim P ≤ d) :
    Peak (B.onRay P) d (coeff (B.chart E) P d) :=
  ⟨_,((B.chart E).dimension P).trans_le h,rfl,B.size_eventual P⟩

theorem Mixed.price {M : ℚ} (hm : Mixed B P a b M) (hp : P.IsPrime) (hd : dim P = 3)
    (hF : F ∉ P) (hf : F ∈ B.frame E a b) :
    coeff (B.chart E) (P ⊔ Ideal.span {F}) 2 ≤ M := by
  have h := hm 1
  rw [one_mul,one_mul,Nat.cast_one,one_mul] at h
  have hI : dim (P ⊔ Ideal.span {F}) ≤ 2 := (cut_drop hp hF).trans_eq (by rw [hd])
  refine (B.ray hI).compare h (Eventually.of_forall (fun m => ?_))
  rw [onRay,rise,le_sub_iff_add_le]
  exact_mod_cast B.size_principal_cut hp hF hf _ _

def imageDim (P : Ideal (MvPolynomial Coord E)) (V : Submodule E (MvPolynomial Coord E)) :=
  finrank E (V.map (Ideal.Quotient.mkₐ E P).toLinearMap)

theorem Standard.growth (h : Standard B) (hx : Marked P x)
    (hV : V ≤ B.frame E a b)
    (hg : 0 < imageDim P V) (hn : 0 < n) (m : ℕ) :
    27*(B.onRay P m)^2*imageDim P V*(n:ℚ)^3 ≤
      (B.rise P (n*(a+3)) (n*(b+3)) (m+1) +
        B.rise P B.a B.b m -
        B.onRay (P ⊔ generated (B.augment V a b)^n) (m+1))^3 := by
  let _ := Submodule.finiteDimensional_of_le hV
  let I := P ⊔ generated (B.augment V a b)^n
  let i := B.a*(m+1)+n*(a+3)
  let j := B.b*(m+1)+n*(b+3)
  let hi : P ≤ I := le_sup_left
  have h₁ := hx.gain hn hg (B.size_pos hx.prime (B.a*m) (B.b*m))
    (fun _ hu => h.enlarge hV x hu)
    (fun _ hr _ hv => h.vacant_product hr hv x)
  apply le_trans h₁
  have h₂ : B.size I (B.a*(m+1)) (B.b*(m+1)) +
      finrank E (B.vacant hi i j) ≤ B.size P i j :=
    (Nat.add_le_add_right (B.size_mono _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _).trans_eq
      (B.vacancy hi i j)
  let u : ℚ := B.size P (B.a*m) (B.b*m)
  have h₃ : (finrank E (B.vacant hi i j):ℚ) - u ≤
      (B.size P i j:ℚ) - u - B.onRay I (m+1) := by
    have h' : B.onRay I (m+1) + (finrank E (B.vacant hi i j):ℚ) ≤ B.size P i j := by
      unfold onRay;exact_mod_cast h₂
    linarith only [h']
  have he : B.rise P (n*(a+3)) (n*(b+3)) (m+1) + B.rise P B.a B.b m =
      (B.size P i j:ℚ) - u := by
    rw [rise,rise]
    unfold i j u
    rw [Nat.mul_succ B.a,Nat.mul_succ B.b,sub_add_sub_cancel]
  rw [he]
  exact (Odd.pow_le_pow (by decide : Odd 3)).mpr h₃

end Box
end Aster71
end
end

/- AsterDoubled71 -/
section
/-! A doubled graph tile loses one or two outer layers.
The second case recovers one index column across all inner layers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

variable {E : Type} [Field E] {F H : MvPolynomial Coord E}

def slab (s v t n : ℕ) := tri (↑(s*(2*n+t))) (↑(v*(2*n+t))) 0

theorem slab_peak (s v t : ℕ) : Peak (slab s v t) 3 ((2*(s:ℚ)-v)*(v:ℚ)^2) := by
  have hh := ((Peak.line (2*s-v) (s*t+1-(v:ℚ)*t/2)).mul
    ((Peak.line (2*v) (v*t+2:ℚ)).power 2)).scale (1/4)
  rw [show (2*s-v)*(2*(v:ℚ))^2*(1/4) = (2*s-v)*(v:ℚ)^2 by ring] at hh
  refine hh.replace (Eventually.of_forall (fun n => ?_))
  unfold slab tri
  push_cast
  ring

structure Doubled (B : Box Coord) (s v : ℕ) : Prop where
  wide : v ≤ s
  pos : 0 < v
  first : B.S = four s
  second : B.T = three v
  left : B.a = 2*s
  right : B.b = 2*v

namespace Doubled
variable (h : Doubled B s v)
include h

theorem raw_bound (hF : F ≠ 0) (hf : H ∣ F) (hcap : F ∈ B.frame E a b)
    (h₁ : a+c = s*(2*n)) (h₂ : b+d = v*(2*n)) :
    B.onRay (Ideal.span {H}) n + raw s v c d ≤ (raw s v (s*(2*n)) (v*(2*n)):ℚ) := by
  have hh := factor_bound hF hf hcap c d
  rw [h₁,h₂,count_raw h.first h.second h.pos,count_raw h.first h.second h.pos] at hh
  rw [Box.onRay,h.left,h.right,mul_comm 2 s,mul_comm 2 v,mul_assoc,mul_assoc]
  exact_mod_cast hh

theorem first_bound (hF : F ≠ 0) (hf : H ∣ F) (hcap : F ∈ B.frame E s v) (n : ℕ) :
    B.onRay (Ideal.span {H}) (n+1) ≤ slab s v 2 n := by
  have hh := h.raw_bound hF hf hcap (n:=n+1) (c:=s*(2*n+1)) (d:=v*(2*n+1)) (by ring) (by ring)
  have hs := slice_cap (Nat.mul_le_mul_right (2*n+2) h.wide)
  rw [Nat.mul_succ 2 n,show 2*n+2=2*n+1+1 by omega,Nat.mul_succ s (2*n+1),
    Nat.mul_succ v (2*n+1),raw_step h.pos,Nat.cast_add,←Nat.mul_succ s,←Nat.mul_succ v] at hh
  exact (le_of_add_le_add_right hh).trans hs

theorem second_bound (hv : 1 < v) (hF : F ≠ 0) (hf : H ∣ F)
    (hcap : F ∈ B.frame E (2*s) (2*v-1)) (n : ℕ) :
    B.onRay (Ideal.span {H}) (n+1) ≤ slab s v 2 n + slab s v 1 n -
      (shell s v*8)*(n:ℚ)^3 := by
  have hh := h.raw_bound hF hf hcap (n:=n+1) (c:=s*(2*n)) (d:=v*(2*n)+1) (by ring)
    (by rw [←add_assoc,add_right_comm,Nat.sub_add_cancel (by omega)]; ring)
  rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,Nat.mul_succ s,Nat.mul_succ v,
    raw_step h.pos,Nat.cast_add] at hh
  have hstep : raw s v (s*(2*n+1)) (v*(2*n+1)) =
      slice (s*(2*n+1)) (v*(2*n+1)) + raw s v (s*(2*n)) (v*(2*n)) := by
    rw [Nat.mul_succ,Nat.mul_succ,raw_step h.pos]
  rw [hstep,Nat.cast_add (slice _ _),←Nat.mul_succ s,←Nat.mul_succ v] at hh
  have h₁ := slice_cap (Nat.mul_le_mul_right (2*n+1) h.wide)
  have h₂ := slice_cap (Nat.mul_le_mul_right (2*n+1+1) h.wide)
  have hc := raw_shell hv h.wide (2*n)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hc
  unfold slab
  rw [show 2*n+2=2*n+1+1 by omega]
  linarith only [hh,h₁,h₂,hc]

end Doubled
end Aster71.Census
end
end

/- AsterProjectExt71 -/
section
/-! Coefficientwise projection after scalar extension. Projection takes
any extended ideal back into the original ideal. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {a b c d e n m l : ℕ} {F G H : MvPolynomial Coord E}
  {u v : MvPolynomial Coord E ⧸ P}
  {V : Submodule E (MvPolynomial Coord E)}
  {U D : Submodule E (MvPolynomial Coord E ⧸ P)}

namespace Extension
variable {L : Type} [Field L] [Algebra E L] {R S : MvPolynomial Coord L}
  {W : Submodule L (MvPolynomial Coord L)} {Q : Ideal (MvPolynomial Coord L)}
  {ℓ : L →ₗ[E] E}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

def project (ℓ : L →ₗ[E] E) : MvPolynomial Coord L →+ MvPolynomial Coord E where
  toFun R := .ofCoeff <| Finsupp.mapRange ℓ ℓ.map_zero R.coeff
  map_zero' := by ext a; simp
  map_add' R S := by ext a;simp

theorem project_coeff (ℓ : L →ₗ[E] E) (R : MvPolynomial Coord L) (a : Coord →₀ ℕ) :
    (project ℓ R).coeff a = ℓ (R.coeff a) := rfl

theorem project_mul (ℓ : L →ₗ[E] E) (R : MvPolynomial Coord L) (F : MvPolynomial Coord E) :
    project ℓ (R * ρ F) = project ℓ R * F := by
  ext a
  rw [project_coeff,coeff_mul,coeff_mul,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [project_coeff,coeff_map,mul_comm,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem project_smul (ℓ : L →ₗ[E] E) (t : L) (F : MvPolynomial Coord E) :
    project ℓ (t • ρ F) = ℓ t • F := by
  ext a
  rw [project_coeff,coeff_smul,coeff_smul,coeff_map,smul_eq_mul,mul_comm,
    ←Algebra.smul_def,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem project_ideal (ℓ : L →ₗ[E] E) (hR : R ∈ P.map ρ) :
    project ℓ R ∈ P := by
  have h : ∀ T : MvPolynomial Coord L, project ℓ (T*R) ∈ P := by
    refine Submodule.span_induction (hx:=hR)
      (p:=fun R _ => ∀ T, project ℓ (T*R) ∈ P) ?_ ?_ ?_ ?_
    · rintro _ ⟨F,hF,rfl⟩ T
      rw [project_mul]
      exact Ideal.mul_mem_left _ _ hF
    · intro T
      rw [mul_zero,map_zero]
      exact P.zero_mem
    · intro R S _ _ hR hS T
      rw [mul_add,map_add]
      exact P.add_mem (hR T) (hS T)
    · intro T R _ hR S
      rw [smul_eq_mul,←mul_assoc]
      exact hR _
  simpa using h 1

theorem contract :
    (P.map ρ).comap ρ = P := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro F hF
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero (α:=L))
  have hh := project_ideal ℓ (P:=P) (R:=ρ F) hF
  have he := project_smul ℓ 1 F
  rw [one_smul,hℓ,one_smul] at he
  rwa [he] at hh

end Extension
end Aster71
end
end

/- AsterExtendRank71 -/
section
/-! An independent list of residue classes remains independent over
the larger field. The rank comparison applies to any smaller extended ideal. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {a b c d e n m l : ℕ} {F G H : MvPolynomial Coord E}
  {u v : MvPolynomial Coord E ⧸ P}
  {V : Submodule E (MvPolynomial Coord E)}
  {U D : Submodule E (MvPolynomial Coord E ⧸ P)}

namespace Extension
variable {L : Type} [Field L] [Algebra E L] {R S : MvPolynomial Coord L}
  {W : Submodule L (MvPolynomial Coord L)} {Q : Ideal (MvPolynomial Coord L)}
  {ℓ : L →ₗ[E] E}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

variable {ι : Type} [Fintype ι] {p : ι → MvPolynomial Coord E}

theorem independent (hQ : Q ≤ P.map ρ)
    (hp : LinearIndependent E (fun i => Ideal.Quotient.mk P (p i))) :
    LinearIndependent L (fun i => Ideal.Quotient.mk Q (ρ (p i))) := by
  rw [Fintype.linearIndependent_iff] at hp ⊢
  intro c hc i
  by_contra hn
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_ne_zero E hn
  apply hℓ
  refine hp (fun i => ℓ (c i)) ?_ i
  have hh : (∑ i,c i • ρ (p i)) ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ L Q (∑ i,c i • ρ (p i)) = _
    rw [map_sum]
    simp_rw [map_smul]
    exact hc
  have he := project_ideal ℓ (hQ hh)
  rw [map_sum] at he
  simp_rw [project_smul] at he
  have hz : Ideal.Quotient.mkₐ E P (∑ i,ℓ (c i) • p i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr he
  rw [map_sum] at hz
  simp_rw [map_smul] at hz
  exact hz

theorem rank [FiniteDimensional E V] [FiniteDimensional L W]
    (hQ : Q ≤ P.map ρ) (hv : ∀ f ∈ V,ρ f ∈ W) :
    Box.imageDim P V ≤ Box.imageDim Q W := by
  let D := V.map (Ideal.Quotient.mkₐ E P).toLinearMap
  let b := Module.finBasis E D
  have hm (i : Fin (finrank E D)) :
      ∃ p ∈ V, Ideal.Quotient.mk P p = (b i).val := (b i).property
  choose p hp he using hm
  have hi : LinearIndependent E (fun i => Ideal.Quotient.mk P (p i)) := by
    simp_rw [he]
    exact b.linearIndependent.map' D.subtype (LinearMap.ker_eq_bot.mpr D.subtype_injective)
  have hj := independent hQ hi
  have hs : Submodule.span L (Set.range (fun i => Ideal.Quotient.mk Q (ρ (p i)))) ≤
      W.map (Ideal.Quotient.mkₐ L Q).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,hv _ (hp i),rfl⟩
  have h := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hj,Fintype.card_fin] at h
  exact h

theorem frame (B : Box Coord) (hF : F ∈ B.frame E a b) : ρ F ∈ B.frame L a b := by
  obtain ⟨h₁,h₂⟩ := B.mem_frame.mp hF
  exact B.mem_frame.mpr ⟨h₁.mapped _,h₂.mapped _⟩

theorem size_le (B : Box Coord) (hQ : Q ≤ P.map ρ) (a b : ℕ) :
    B.size P a b ≤ B.size Q a b :=
  rank (V:=B.frame E a b) (W:=B.frame L a b) hQ (fun _ h => frame _ h)

theorem weight_same (w : Coord → ℕ) (F : MvPolynomial Coord E) :
    weightedTotalDegree w (ρ F) = weightedTotalDegree w F := by
  have hs : (ρ F).support = F.support := by
    ext i
    rw [MvPolynomial.mem_support_iff,MvPolynomial.mem_support_iff,coeff_map]
    exact (map_ne_zero_iff _ (algebraMap E L).injective)
  rw [weightedTotalDegree,hs]
  rfl

theorem principal_same (B : Box Coord) (hF : F ≠ 0) (a b : ℕ) :
    B.size ((Ideal.span {F}).map ρ) a b = B.size (Ideal.span {F}) a b := by
  rw [Ideal.map_span,Set.image_singleton]
  have h' : ρ F ≠ 0 := fun e => hF (MvPolynomial.map_injective _ (algebraMap E L).injective
    (e.trans (map_zero ρ).symm))
  by_cases h : a < weightedTotalDegree B.S F ∨ b < weightedTotalDegree B.T F
  · rw [B.size_zero hF h,B.size_zero h' (by rw [weight_same,weight_same];exact h)]
  push Not at h
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h.1
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h.2
  exact Nat.add_right_cancel ((B.size_principal h' (weight_same _ _) (weight_same _ _) c d).trans
    (B.size_principal hF rfl rfl c d).symm)

end Extension
end Aster71
end
end

/- AsterSimplePoint71 -/
section
/-! After passing to a separable closure an irreducible equation with
nonzero last partial admits the required chart. Project the bad locus and
then specialize away from its equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {a b c d e n m l : ℕ} {F G H : MvPolynomial Coord E}
  {u v : MvPolynomial Coord E ⧸ P}
  {V : Submodule E (MvPolynomial Coord E)}
  {U D : Submodule E (MvPolynomial Coord E ⧸ P)}

theorem partial_out {i : Coord} (hd : pderiv i H ≠ 0) : pderiv i H ∉ Ideal.span {H} := by
  intro h
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp h
  have hh : H*q ≠ 0 := hq ▸ hd
  have he := partial_degree i hd
  rw [hq,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at he
  omega

theorem hyper_dim (hp : Prime H) : dim (Ideal.span {H}) = 3 := by
  have h := natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
    (Ideal.isPrime_span_singleton_of_prime hp).ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at h
  exact Nat.succ.inj h

namespace Projection
variable {x : Coord → E}

theorem projected_bad (hp : Prime H) (hd : pderiv 3 H ≠ 0) :
    ∃ f : MvPolynomial (Fin 3) E,lower E f ≠ 0 ∧
      lower E f ∈ Ideal.span {H} ⊔ Ideal.span {pderiv 3 H} := by
  let I := Ideal.span {H} ⊔ Ideal.span {pderiv 3 H}
  have he : dim I ≤ 2 :=
    (cut_drop (Ideal.isPrime_span_singleton_of_prime hp) (partial_out hd)).trans_eq
      (by rw [hyper_dim hp])
  have h : dim (base I) ≤ 2 := (natDegree_affineHilbertPolynomial_le_of_injective _
    (inclusion_inj I)).trans he
  have hn : base I ≠ ⊥ := by
    intro h'
    rw [h',dim,natDegree_affineHilbertPolynomial_bot,Nat.card_eq_fintype_card,Fintype.card_fin] at h
    omega
  obtain ⟨f,hf,hf'⟩ : ∃ f ∈ base I, f ≠ 0 := by
    by_contra! hh
    exact hn (eq_bot_iff.mpr (fun f hf => Ideal.mem_bot.mpr (hh f hf)))
  exact ⟨f,(map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
    hf',hf⟩

theorem vary_lower (x : Coord → E) (f : MvPolynomial (Fin 3) E) :
    vary (eval x) (lower E f) = Polynomial.C (eval x (lower E f)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [lower,vary_C]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,map_mul,hf]
    congr 1
    have hi : i.castSucc ≠ 3 := by fin_cases i <;> decide
    simp [lower,vary_X,line,hi]

theorem vary_eval (x : Coord → E) (t : E) (H : MvPolynomial Coord E) :
    Polynomial.eval t (vary (eval x) H) = eval (Function.update x 3 t) H := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [vary_C]
  | add a b ha hb => rw [map_add,Polynomial.eval_add,map_add,ha,hb]
  | mul_X f i hf =>
    rw [map_mul,Polynomial.eval_mul,map_mul,hf]
    by_cases hi : i=3
    · subst i;simp [vary_X,line]
    simp [vary_X,line,hi]

theorem simple_point [Infinite E] [IsSepClosed E] (hp : Prime H) (hd : pderiv 3 H ≠ 0) :
    ∃ x : Coord → E,Marked (Ideal.span {H}) x := by
  obtain ⟨f,hf,hf'⟩ := projected_bad hp hd
  obtain ⟨x,hx⟩ : ∃ x : Coord → E,eval x (lower E f * pderiv 3 H) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hf hd (MvPolynomial.funext (fun x => (h x).trans (map_zero _).symm))
  rw [map_mul] at hx
  have h₀ := left_ne_zero_of_mul hx
  have h₁ := right_ne_zero_of_mul hx
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hf'
  obtain ⟨p,rfl⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hb
  let g := vary (eval x) H
  have hd' : Polynomial.derivative g ≠ 0 := by
    unfold g
    rw [diff]
    intro h
    exact h₁ (by rw [←recover (eval x) (pderiv 3 H),h,Polynomial.eval_zero])
  have hsep : g.Separable := by
    let v := Polynomial.C (eval x (lower E f))⁻¹
    refine ⟨v * vary (eval x) p, v * vary (eval x) q,?_⟩
    have h := congrArg (vary (eval x)) he
    rw [map_add,map_mul,map_mul,vary_lower,←diff] at h
    unfold g
    rw [mul_assoc,mul_assoc,←mul_add,mul_comm _ (vary (eval x) H),
      mul_comm _ (Polynomial.derivative _),h]
    unfold v
    rw [←map_mul,inv_mul_cancel₀ h₀,map_one]
  have hdg : g.degree ≠ 0 := by
    intro h
    apply hd'
    have hh : g.natDegree = 0 := Nat.eq_zero_of_le_zero
      (Polynomial.natDegree_le_iff_degree_le.mpr (by simp [h]))
    rw [Polynomial.eq_C_of_natDegree_eq_zero hh,Polynomial.derivative_C]
  obtain ⟨t,ht⟩ := IsSepClosed.exists_root g hdg hsep
  refine ⟨Function.update x 3 t,marked hp ?_ ?_⟩
  · rw [←vary_eval];exact ht
  rw [←vary_eval,←diff]
  exact hsep.eval₂_derivative_ne_zero (RingHom.id E) ht

end Projection
end Aster71
end
end

/- AsterGraphVolume71 -/
section
/-! Graph coefficients at the doubled scale, divided by eight
after multiplying by the threefold factorial. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

variable {E : Type} [Field E] {F H : MvPolynomial Coord E} {G : Graph E}

def firstCost (s v : ℚ) := (6*s*v^2-3*v^3)/4
def secondCost (s v : ℚ) := (4*s*v^2+(2*v-1)*(4*s*v-3*v^2))/4

namespace Doubled
variable (h : Doubled B s v)
include h

theorem first_cost (hc : G.Component H) (ha : G.a = 0) :
    coeff (B.chart E) (Ideal.span {H}) 3 * 6 / 8 ≤ firstCost s v := by
  have hf : H ∣ MvPolynomial.X 3 := by
    have hh := hc.factor
    rw [Graph.eqn,ha,zero_mul,add_zero] at hh
    exact (hc.prime.dvd_or_dvd hh).resolve_left fun h => hc.unit (Ideal.mem_span_singleton.mpr h)
  have hx : MvPolynomial.X 3 ∈ B.frame E s v := by
    rw [B.mem_frame,h.first,h.second]
    exact ⟨WeightCap.var _,WeightCap.var _⟩
  have hl := ((B.ray (hyper_dim hc.prime).le).shift 1).compare (slab_peak s v 2)
    (Eventually.of_forall (h.first_bound (MvPolynomial.X_ne_zero _) hf hx))
  unfold firstCost
  linarith only [hl]

theorem eqn_frame (hb : G.Bounded s v) (hv : 3 ≤ v) :
    G.eqn ∈ B.frame E (2*s) (2*v-1) := by
  have hs := h.wide
  have hA : WeightCap (four s) s G.A := G.lower.reweight (WeightCap.of_total hb.degA)
    (fun i hi => by fin_cases i <;> first | rfl | contradiction)
  have hQ : WeightCap (four s) (s+1) G.Q := G.fixed.reweight (WeightCap.of_total hb.degQ)
    (fun i hi => by fin_cases i <;> first | rfl | contradiction)
  have hA' : WeightCap (three v) (v-1) G.A := G.lower.reweight hb.indA
    (fun i hi => by fin_cases i <;> first | rfl | contradiction)
  have hQ' : WeightCap (three v) (v+2) G.Q := G.fixed.reweight hb.indQ
    (fun i hi => by fin_cases i <;> first | rfl | contradiction)
  have hx : WeightCap (four s) s (MvPolynomial.X 3 : MvPolynomial Coord E) := WeightCap.var 3
  have hx' : WeightCap (three v) v (MvPolynomial.X 3 : MvPolynomial Coord E) := WeightCap.var 3
  have ha : WeightCap (four s) (s-1) G.a := hA.pd 2
  have ha' : WeightCap (three v) (v-1-2) G.a := hA'.pd 2
  rw [B.mem_frame,h.first,h.second]
  exact ⟨((hA.mul hx).mono (by omega)).add ((ha.mul hQ).mono (by omega)),
    ((hA'.mul hx').mono (by omega)).add ((ha'.mul hQ').mono (by omega))⟩

theorem second_cost (hc : G.Component H) (hb : G.Bounded s v) (hv : 3 ≤ v) :
    coeff (B.chart E) (Ideal.span {H}) 3 * 6 / 8 ≤ secondCost s v := by
  have hn : G.eqn ≠ 0 := by
    intro he
    apply hc.unit
    rw [←G.pd_eqn,he,map_zero];exact Ideal.zero_mem _
  have hh := ((slab_peak s v 2).sum (slab_peak s v 1)).sub
    ((Peak.linear.power 3).scal (shell s v*8))
  have hl := ((B.ray (hyper_dim hc.prime).le).shift 1).compare hh
    (Eventually.of_forall (h.second_bound (by omega) hn hc.factor (h.eqn_frame hb hv)))
  unfold shell at hl
  unfold secondCost
  linarith only [hl]

end Doubled
end Aster71.Census
end
end

/- AsterGraphCount71 -/
section
/-! A regular graph sample bound using the two explicit numerical
degrees in the last coordinate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Graph
open MvPolynomial

theorem Bounded.high (h : G.Bounded s v₀) (ha : G.a ≠ 0) : 3 ≤ v₀ := by
  have h₂ : (2:Coord) ∈ G.A.vars := by
    by_contra hh
    exact ha (pderiv_eq_zero_of_notMem_vars hh)
  obtain ⟨x,hx,hx'⟩ := coord_term h₂
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := h.indA _ hx
  rw [map_add,Finsupp.weight_single,one_smul] at he
  change _ + 2 ≤ v₀-1 at he
  omega

open Census

theorem regular_count [CharP E 2130706433]
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hb : G.Bounded s v₀) (hs : s ≤ 19) (hv : v₀ ≤ 4)
    (he : ∀ z ∈ T,eval (j₀ z) G.law = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) G.A ≠ 0)
    (hshort : ShortEq k G.law)
    (h₁ : firstCost s v₀ ≤ e)
    (h₂ : G.a ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e) :
    (T.card:ℚ) ≤ 565000000000000*e := by
  rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
  · have h₀ : (v₀:ℚ) ≤ s := by exact_mod_cast hb.wide
    have hn : 0 ≤ e := le_trans (by
      unfold firstCost
      linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
        (show (0:ℚ) ≤ (v₀:ℚ)^3 by positivity)]) h₁
    rw [ht,card_empty,Nat.cast_zero]
    positivity
  have hd : ∀ y ∈ T,eval (G.point (j₀ y)) G.A ≠ 0 := by
    intro y hy
    rw [G.keep G.lower];exact ha y hy
  obtain ⟨R,hR⟩ := component (G.eval_eqn (he _ hz)) (hd _ hz)
  let B₀ := graphBox s v₀ hb.pos hb.wide
  have hh : Doubled B₀ s v₀ := ⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
  have hc : Board k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R :=
    ⟨hp,G.jet hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
      fun y hy => G.regular (hj.aligned _ hy) (he _ hy) (ha _ hy),
      fun y hy => hR.sites (G.eval_eqn (he _ hy)) (hd _ hy),hR,hshort⟩
  have hl : coeff (B₀.chart E) (Ideal.span {R}) 3 * 6 / 8 ≤ e := by
    by_cases hx : G.a = 0
    · exact (hh.first_cost hR hx).trans h₁
    exact (hh.second_cost hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
  linarith only [hc.count,hl]

end Graph
end Aster71
end
end

/- AsterGraphDecomp71 -/
section
/-! A scalar law of index below six is a linear graph in the last coordinate. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

theorem active_of_cap (h : WeightCap Fin.val i.val Q) : active Q i := by
  intro j hj
  obtain ⟨x,hx,hx'⟩ := coord_term hj
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := h _ hx
  rw [map_add,Finsupp.weight_single,one_smul] at he
  exact (Nat.le_add_left ..).trans he

theorem lower_of_cap (h : WeightCap Fin.val 5 Q) (hd : pderiv 3 Q = 0) : active Q 2 := by
  intro i hi
  by_contra hn
  have h₃ : i=3 := by fin_cases i <;> first | rfl | contradiction
  subst i
  obtain ⟨x,hx,hx'⟩ := coord_term hi
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := h _ hx
  rw [map_add,Finsupp.weight_single,one_smul] at he
  have hh : Fin.val = three 3 := by
    ext i
    fin_cases i <;> rfl
  rw [hh,three_fee] at he
  change _ + 3 ≤ 5 at he
  have ht : y 3 = 0 := by omega
  apply mem_support_iff.mp hx
  have hc := congrArg (fun f : MvPolynomial Coord E => f.coeff y) hd
  simp [coeff_pderiv,ht] at hc
  exact hc

theorem graph_decomp (h : Law Q 3 b (v+2)) (hv : 0 < v) (hv' : v ≤ 3)
    (hs : v ≤ s) (hb : b ≤ s+1) :
    ∃ G : Graph E,G.law = Q ∧ G.Bounded s v := by
  let A := pderiv 3 Q
  let C₀ := Q-A*MvPolynomial.X 3
  have hi : WeightCap Fin.val (v-1) A := by
    have h' := h.index.pd 3
    change WeightCap Fin.val (v+2-3) A at h'
    exact h'.mono (by omega)
  have hA : active A 2 := active_of_cap (hi.mono (show v-1 ≤ 2 by omega))
  have hA' : active (pderiv 2 A) 0 := active_of_cap ((hi.pd 2).mono (show v-1-2 ≤ 0 by omega))
  have he : WeightCap Fin.val (v+2) C₀ :=
    h.index.sub ((hi.mul (WeightCap.var 3)).mono (show v-1+3 ≤ v+2 by omega))
  have hd : active C₀ 2 := lower_of_cap (he.mono (by omega)) (by
    rw [show C₀=Q-A*MvPolynomial.X 3 from rfl,map_sub,pderiv_mul,hA.silent (by decide)]
    simp [A])
  have ho : A.totalDegree ≤ s :=
    total_of_cap (((WeightCap.of_total h.ordinary).pd 3).mono (show b-1 ≤ s by omega))
  have hc : C₀.totalDegree ≤ s+1 :=
    total_of_cap (((WeightCap.of_total h.ordinary).mono hb).sub
      ((WeightCap.of_total ho).mul (WeightCap.var 3)))
  let G : Graph E := ⟨A,C₀,hA,hd,hA'⟩
  exact ⟨G,add_sub_cancel _ _,hv,hs,ho,hc,hi,he⟩

end Aster71
end
end

/- AsterExtensionGain71 -/
section
/-! A rational smooth point after any field extension suffices for
the product bound in the original coordinate ring. No smooth sample is required. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {a b c d e n m l : ℕ} {F G H : MvPolynomial Coord E}
  {u v : MvPolynomial Coord E ⧸ P}
  {V : Submodule E (MvPolynomial Coord E)}
  {U D : Submodule E (MvPolynomial Coord E ⧸ P)}

namespace Extension
variable {L : Type} [Field L] [Algebra E L] {R S : MvPolynomial Coord L}
  {W : Submodule L (MvPolynomial Coord L)} {Q : Ideal (MvPolynomial Coord L)}
  {ℓ : L →ₗ[E] E}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

variable {B : Box Coord} {x : Coord → L}
open Box

theorem growth (h : Standard B) (hF : F ≠ 0)
    (hx : Marked ((Ideal.span {F}).map ρ) x)
    (hV : V ≤ B.frame E a b)
    (hg : 0 < imageDim (Ideal.span {F}) V) (hn : 0 < n) (m : ℕ) :
    27*(B.onRay (Ideal.span {F}) m)^2*imageDim (Ideal.span {F}) V*(n:ℚ)^3 ≤
      (B.rise (Ideal.span {F}) (n*(a+3)) (n*(b+3)) (m+1) +
        B.rise (Ideal.span {F}) B.a B.b m -
        B.onRay (Ideal.span {F} ⊔ generated (B.augment V a b)^n) (m+1))^3 := by
  let W := B.frame L a b ⊓ ((generated V).map ρ).restrictScalars L
  have hW : W ≤ B.frame L a b := inf_le_left
  have _ := Submodule.finiteDimensional_of_le hV
  have _ := Submodule.finiteDimensional_of_le hW
  have hh := rank (P:=Ideal.span {F}) (Q:=(Ideal.span {F}).map ρ)
    (V:=V) (W:=W) le_rfl (fun _ hv =>
      ⟨frame B (hV hv),Ideal.mem_map_of_mem _ (Ideal.subset_span hv)⟩)
  have hk : generated (B.augment W a b) ≤ (generated (B.augment V a b)).map ρ := by
    have h₀ : generated V ≤ generated (B.augment V a b) :=
      Ideal.span_mono (h.includes hV)
    have h₁ : generated W ≤ (generated V).map ρ :=
      Ideal.span_le.mpr (fun _ hp => hp.2)
    have h₂ : generated (B.augment W a b) ≤ generated W :=
      Ideal.span_le.mpr (fun _ hp => hp.2)
    exact h₂.trans (h₁.trans (Ideal.map_mono h₀))
  have hi : (Ideal.span {F}).map ρ ⊔ generated (B.augment W a b)^n ≤
      (Ideal.span {F} ⊔ generated (B.augment V a b)^n).map ρ := by
    rw [Ideal.map_sup,Ideal.map_pow]
    exact sup_le_sup_left (Ideal.pow_right_mono hk _) _
  have hs := size_le B hi (B.a*(m+1)) (B.b*(m+1))
  have h₃ := h.growth hx hW (hg.trans_le hh) hn m
  simp only [onRay,rise,principal_same B hF] at h₃
  refine le_trans ?_ (h₃.trans ((Odd.pow_le_pow (by decide : Odd 3)).mpr
    (sub_le_sub_left (Nat.cast_le.mpr hs) _)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity)) (by positivity)

end Extension

structure Accessible (P : Ideal (MvPolynomial Coord E)) : Prop where
  prime : P.IsPrime
  principal : ∃ F ≠ 0,P = Ideal.span {F}
  point : ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (x : Coord → L),
    Marked (P.map (MvPolynomial.map (algebraMap E L))) x

theorem Accessible.growth {B : Box Coord}
    (hx : Accessible P) (h : B.Standard) (hV : V ≤ B.frame E a b)
    (hg : 0 < Box.imageDim P V) (hn : 0 < n) (m : ℕ) :
    27*(B.onRay P m)^2*Box.imageDim P V*(n:ℚ)^3 ≤
      (B.rise P (n*(a+3)) (n*(b+3)) (m+1) +
        B.rise P B.a B.b m -
        B.onRay (P ⊔ generated (B.augment V a b)^n) (m+1))^3 := by
  obtain ⟨F,hF,rfl⟩ := hx.principal
  obtain ⟨L,hL,hE,x,hx⟩ := hx.point
  exact Extension.growth h hF hx hV hg hn m

end Aster71
end
end

/- AsterCharges71 -/
section
/-! Separation of uniform fixed charges and variable moving charges.
The two weights are arbitrary positive integral rescalings, so that
we can optimize over all rational thresholds later. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

variable {A C K W : Ideal (MvPolynomial σ E)} {f : MvPolynomial σ E} {m n r : ℕ}
  {V : Submodule E (MvPolynomial σ E)}

theorem RateCap.scale (h : RateCap B I T u w d b) (r : ℕ) :
    RateCap B I T u (fun z => r * w z) d (r*b) := by
  intro P hi hp hd
  rw [load_scale,mul_assoc]
  exact cap_scale (h P hi hp hd) r

theorem RateCap.weight (h : RateCap B I T u w d b) (hw : ∀ z ∈ T,v z ≤ w z) :
    RateCap B I T u v d b :=
  fun P hi hp hd => cap_mono (h P hi hp hd) (load_mono hw) le_rfl

namespace Moving
variable (p : Moving P V d)

theorem surface (hd : 0 < d) (h : RateCap B P T u w d c) (hc : 0 ≤ c)
    [Infinite E] :
    Cap (load p.support T u w) d (c*coeff B p.fixed d) := by
  refine RateCap.fixed (h.restrict (le_sup_left.trans le_sup_left)) hc hd p.dim_support p.order
    (p.annihilates.trans le_sup_left) ?_
  intro I hi hp he hk
  have hg : p.g^p.m ∈ I := hi (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  exact p.avoids B hk hp he (hp.mem_of_pow_mem _ hg)

theorem residual (hd : 1 < d) (h : RateCap B P T u (fun _ => 1) (d-1) b)
    (hb : 0 ≤ b) (hc : Allowed B p.g c) (hv : ∀ z ∈ T,p.g ∈ P ⊔ thick (u z) (v z)) :
    RateCap B p.moving T u v d (b*c) := by
  intro I hi hp he
  have hP : P ≤ I := le_sup_left.trans (Ideal.le_colon.trans hi)
  simpa only [one_mul] using h.cut hb hd hP hp he (p.avoids B hi hp he) hc
    (fun z hz => sup_le_sup_right hP _ (hv z hz))

theorem charge [Infinite E] {a : ℚ} {q r : ℕ}
    (hd : 1 < d) (hs : RateCap B P T u (fun _ => 1) d a)
    (ht : RateCap B P T u (fun _ => 1) (d-1) b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hG : Allowed B p.g c)
    (hv : ∀ z ∈ T,p.g ∈ P ⊔ thick (u z) (v z))
    (hw : ∀ z ∈ T,w z ≤ q) (hw' : ∀ z ∈ T,w z ≤ r*v z) :
    Cap (load p.first T u w) d (q*a*coeff B p.fixed d + r*(b*c)*coeff B p.moving d) := by
  have h₁ := p.surface (by omega) ((hs.scale q).weight (v:=w) (by simpa using hw)) (by positivity)
  have h₂ := (((p.residual hd ht hb hG hv).scale r).weight hw').all
    (by positivity) (by omega) p.dim_moving
  exact Cap.plus (load_subadd (p.g^p.m)) h₁ h₂ le_rfl

theorem parent [Infinite E] {a : ℚ} {q r : ℕ}
    (hd : 1 < d) (hs : RateCap B P T u (fun _ => 1) d a)
    (ht : RateCap B P T u (fun _ => 1) (d-1) b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hG : Allowed B p.g c)
    (hv : ∀ F ∈ V,∀ z ∈ T,F ∈ P ⊔ thick (u z) (v z))
    (hw : ∀ z ∈ T,w z ≤ q) (hw' : ∀ z ∈ T,w z ≤ r*v z) :
    Cap (load P T u (fun z => w z * v z)) (d+1)
      ((q*a*coeff B p.fixed d + r*(b*c)*coeff B p.moving d)/((d+1:ℕ):ℚ)) := by
  refine load_cut (hv _ p.f_mem) (by omega)
    (p.charge hd hs ht ha hb hc hG (hv _ p.g_mem) hw hw') ?_
  rw [mul_div_cancel₀ _ (by positivity)]

end Moving
end Aster71
end
end

/- AsterDeficit71 -/
section
/-! The cubic section deficit. One comparison takes the coefficient
of the tile parameter, the next the coefficient of the power parameter. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {a b c d e n m l : ℕ} {F G H : MvPolynomial Coord E}
  {u v : MvPolynomial Coord E ⧸ P}
  {V : Submodule E (MvPolynomial Coord E)}
  {U D : Submodule E (MvPolynomial Coord E ⧸ P)}

namespace Box
variable {B : Box Coord} {x : Coord → E} {s t : ℕ}
open BM

variable {M R : ℚ} {p : Moving P (B.augment V a b) 2}

theorem Standard.mixed_power (h : Standard B) (hx : Accessible P)
    (hP : dim P = 3) (hV : V ≤ B.frame E a b)
    (hg : 0 < imageDim P V)
    (hm : Mixed B P (a+3) (b+3) M) (hr : Mixed B P B.a B.b R)
    (hn : 0 < n) (hi : dim (P ⊔ generated (B.augment V a b)^n) ≤ 2) :
    27*(coeff (B.chart E) P 3)^2*imageDim P V*(n:ℚ)^3 ≤
      ((n:ℚ)*M+R-coeff (B.chart E) (P ⊔ generated (B.augment V a b)^n) 2)^3 := by
  have h₁ := (((((B.ray hP.le).power 2).scal 27).scale (imageDim P V)).scale ((n:ℚ)^3))
  have h₂ := hr 1
  rw [one_mul,one_mul,Nat.cast_one,one_mul] at h₂
  have h₃ := ((((hm n).shift 1).sum h₂).sub ((B.ray hi).shift 1)).power 3
  exact h₁.compare h₃ (Eventually.of_forall (hx.growth h hV hg hn))

theorem Standard.deficit (h : Standard B) (hx : Accessible P)
    (hP : dim P = 3) (hV : V ≤ B.frame E a b)
    (hg : 0 < imageDim P V)
    (hm : Mixed B P (a+3) (b+3) M) (hr : Mixed B P B.a B.b R)
    (p : Moving P (B.augment V a b) 2) :
    27*(coeff (B.chart E) P 3)^2*imageDim P V ≤
      (M-coeff (B.chart E) p.fixed 2)^3 := by
  let N := p.m+1
  let D := 27*(coeff (B.chart E) P 3)^2*imageDim P V
  let Z₀ := coeff (B.chart E) p.fixed 2
  have h₀ (j : ℕ) : D*((j:ℚ)+N)^3 ≤ ((M-Z₀)*(j:ℚ)+(M*N+R))^3 := by
    let n := N+j
    have hn : 0 < n := by unfold n N;omega
    have h₁ : p.f^n ∉ P := fun h' => p.proper (hx.prime.mem_of_pow_mem _ h')
    have h₂ : P ⊔ Ideal.span {p.f^n} ≤ P ⊔ generated (B.augment V a b)^n :=
      sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.pow_mem_pow (Ideal.subset_span p.f_mem) _)) _
    have h₃ := (natDegree_affineHilbertPolynomial_le_of_le h₂).trans
      ((cut_drop hx.prime h₁).trans_eq (show dim P - 1 = 2 by omega))
    have h₄ := p.growth (B.chart E) hx.prime hP j
    have he : (j:ℚ)+N=(n:ℚ) := by rw [←Nat.cast_add,add_comm j N]
    rw [he]
    refine (h.mixed_power hx hP hV hg hm hr hn h₃).trans
      ((Odd.pow_le_pow (by decide : Odd 3)).mpr ?_)
    rw [←he]
    unfold Z₀
    change (j:ℚ)*coeff (B.chart E) p.fixed 2 ≤
      coeff (B.chart E) (P ⊔ generated (B.augment V a b)^n) 2 at h₄
    linarith only [h₄]
  have h₅ := ((Peak.line 1 (N:ℚ)).power 3).scal D
  have h₆ := (Peak.line (M-Z₀) (M*N+R)).power 3
  simpa only [one_mul,one_pow,mul_one] using
    h₅.compare h₆ (Eventually.of_forall (fun j => by simpa only [one_mul] using h₀ j))

theorem Standard.total (h : Standard B)
    (hp : P.IsPrime) (hd : dim P = 3)
    (hm : Mixed B P (a+3) (b+3) M) (p : Moving P (B.augment V a b) 2) :
    coeff (B.chart E) p.fixed 2 + coeff (B.chart E) p.moving 2 ≤ M :=
  p.total.trans (hm.price hp hd p.proper p.f_mem.1)

end Box
end Aster71
end
end

/- AsterClip71 -/
section
/-! Integral weights truncate each sample's contact order. Optimizing
with a rational threshold incurs the exact square-root allowance. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Filter Finset

variable {a b c t : ℚ} {d e m n k : ℕ} {f g h : ℕ → ℚ}

variable {ι : Type} {S : Finset ι} {u v : ι → ℕ} {A B ε : ℚ}

theorem clipped_cost (q r t l : ℕ) :
    4*r*q*((t*l:ℕ):ℚ) ≤ 4*r*((min q (r*t)*t*l:ℕ):ℚ)+(q:ℚ)^2*l := by
  by_cases h : q ≤ r*t
  · rw [min_eq_left h]
    push_cast
    nlinarith only [show 0 ≤ (q:ℚ)^2*l by positivity]
  rw [min_eq_right (le_of_not_ge h)]
  push_cast
  nlinarith only [show 0 ≤ ((q:ℚ)-2*r*t)^2*l by positivity]

theorem clipped_sum (q r : ℕ) :
    4*r*q*((∑ i ∈ S,v i*u i:ℕ):ℚ) ≤
      4*r*((∑ i ∈ S,min q (r*v i)*v i*u i:ℕ):ℚ)+(q:ℚ)^2*((∑ i ∈ S,u i:ℕ):ℚ) := by
  rw [Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i _ => clipped_cost q r _ _

theorem clip_target {N : ℕ} (hN : 0 < N) (hε : 0 < ε) :
    ∃ q r : ℕ,0 < q ∧ 0 < r ∧ (q:ℚ)*N=2*r*ε := by
  have hn := Rat.num_pos.mpr hε
  have he : (ε.num.natAbs:ℤ) = ε.num := Int.natAbs_of_nonneg hn.le
  refine ⟨2*ε.num.natAbs,ε.den*N,by have hh := Int.natAbs_pos.mpr hn.ne';omega,
    Nat.mul_pos ε.den_pos hN,?_⟩
  have hc : (ε.num.natAbs:ℚ) = ε*ε.den := by
    rw [←Int.cast_natCast,he]
    exact ((div_eq_iff (by exact_mod_cast ε.den_ne_zero : (ε.den:ℚ)≠0)).mp ε.num_div_den)
  rw [Nat.cast_mul,Nat.cast_mul,hc]
  push_cast
  ring

theorem clip_optimized (hN : 0 < ∑ i ∈ S,u i) (hε : 0 < ε)
    (hB : B*((∑ i ∈ S,u i:ℕ):ℚ) ≤ ε^2)
    (h : ∀ q r : ℕ,((∑ i ∈ S,min q (r*v i)*v i*u i:ℕ):ℚ) ≤ q*A+r*B) :
    ((∑ i ∈ S,v i*u i:ℕ):ℚ) ≤ A+ε := by
  let N := (∑ i ∈ S,u i:ℕ)
  obtain ⟨q,r,hq,hr,he⟩ := clip_target hN hε
  have h₀ : (r:ℚ)*B ≤ (q:ℚ)*ε/2 := by
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < N by exact_mod_cast hN)
    have hmul := mul_le_mul_of_nonneg_left hB (show 0 ≤ (r:ℚ) by positivity)
    unfold N
    linarith only [hmul,congrArg (· * ε) he]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 4*r*q by positivity)
  have h₁ := mul_le_mul_of_nonneg_left ((h q r).trans (add_le_add_right h₀ _))
    (show (0:ℚ) ≤ 4*r by positivity)
  linarith only [clipped_sum (S:=S) (u:=u) (v:=v) q r,h₁,congrArg (· * (q:ℚ)) he]

end Aster71
end
end

/- AsterScene71 -/
section
/-! The two-cap section bound with arbitrary local orders and an
exact rational error term. All degrees and prices use the tile embedding. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {a b c d e n m l : ℕ} {F G H : MvPolynomial Coord E}
  {u v : MvPolynomial Coord E ⧸ P}
  {V : Submodule E (MvPolynomial Coord E)}
  {U D : Submodule E (MvPolynomial Coord E ⧸ P)}

namespace Box
variable {B : Box Coord} {x : Coord → E} {s t : ℕ}
open BM

variable {J : Type} {T : Finset J} {j : J → Coord → E} {w v : J → ℕ}
  {A C L M R Y₀ ε : ℚ}

theorem frame_allowed (h : F ∈ B.frame E a b)
    (hc : 0 ≤ C) (ha : (a:ℚ) ≤ C*B.a) (hb : (b:ℚ) ≤ C*B.b) :
    Allowed (B.chart E) F C := by
  let l := C.den
  let k := C.num.natAbs
  have hl : 0 < l := C.den_pos
  have he : (k:ℚ) = l*C := by
    have he' : (C.num.natAbs:ℤ) = C.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hc)
    unfold k l
    rw [mul_comm,←Int.cast_natCast,he']
    exact ((div_eq_iff (by exact_mod_cast C.den_ne_zero : (C.den:ℚ)≠0)).mp C.num_div_den)
  have hh {a b : ℕ} (h : (a:ℚ) ≤ C*b) : l*a ≤ b*k := by
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (l:ℚ) by positivity)
    rw [←mul_assoc,←he,mul_comm (k:ℚ)] at h'
    exact_mod_cast h'
  obtain ⟨h₁,h₂⟩ := B.mem_frame.mp h
  exact ⟨l,k,hl,B.lift ((h₁.pow l).mono (hh ha)) ((h₂.pow l).mono (hh hb)),he.le⟩

structure Scene (B : Box Coord) (H : MvPolynomial Coord E) (T : Finset J)
    (j : J → Coord → E) (w : J → ℕ) (A C : ℚ) : Prop where
  prime : Prime H
  standard : B.Standard
  orders : ∀ z ∈ T,H ∈ thick (j z) (w z)
  weight : 0 < ∑ z ∈ T,w z
  fixed : RateCap (B.chart E) (Ideal.span {H}) T j (fun _ => 1) 2 A
  mobile : RateCap (B.chart E) (Ideal.span {H}) T j (fun _ => 1) 1 C
  fixed_nonneg : 0 ≤ A
  mobile_nonneg : 0 ≤ C

namespace Scene
variable (h : Scene B H T j w A C)
include h

theorem hp : (Ideal.span {H}).IsPrime := Ideal.isPrime_span_singleton_of_prime h.prime

theorem dimension : dim (Ideal.span {H}) = 3 := by
  have hh := natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.ne_zero h.hp.ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hh
  exact Nat.succ.inj hh

theorem proper (hn : F ∉ Ideal.span {H}) (hF : F ∈ B.frame E a b)
    (hm : Mixed B (Ideal.span {H}) a b M)
    (hv : ∀ z ∈ T,F ∈ Ideal.span {H} ⊔ thick (j z) (v z)) :
    ((∑ z ∈ T,v z*w z:ℕ):ℚ) ≤ 2*A*M := by
  have hd : dim (Ideal.span {H} ⊔ Ideal.span {F}) ≤ 2 :=
    (cut_drop h.hp hn).trans_eq (by rw [h.dimension])
  have hc := h.fixed.bound h.fixed_nonneg (by decide) le_sup_left hd
    (mul_le_mul_of_nonneg_left (hm.price h.hp h.dimension hn hF) h.fixed_nonneg)
  have hl := load_cut hv (d:=3) (b:=A*M/3) (by decide) hc
    (by norm_num;linarith)
  have hh := cap_order (by simp) h.orders hl
  simp only [one_mul] at hh
  norm_num [Nat.factorial] at hh ⊢
  linarith only [hh]

theorem moving [Infinite E] (p : Moving (Ideal.span {H}) (B.augment V a b) 2)
    (ht : Mixed B (Ideal.span {H}) (a+3) (b+3) M)
    (hy : M ≤ Y₀) (hl : 0 ≤ L)
    (ha : ((a+3:ℕ):ℚ) ≤ L*B.a) (hb : ((b+3:ℕ):ℚ) ≤ L*B.b)
    (hε : 0 < ε) (hε' : 2*(C*L)*Y₀*((∑ z ∈ T,w z:ℕ):ℚ) ≤ ε^2)
    (hv : ∀ F ∈ V,∀ z ∈ T,F ∈ Ideal.span {H} ⊔ thick (j z) (v z)) :
    ((∑ z ∈ T,v z*w z:ℕ):ℚ) ≤ 2*A*coeff (B.chart E) p.fixed 2 + ε := by
  have ho : ∀ F ∈ B.augment V a b,∀ z ∈ T,F ∈ Ideal.span {H} ⊔ thick (j z) (v z) := by
    intro F hF z hz
    have hh : generated V ≤ Ideal.span {H} ⊔ thick (j z) (v z) :=
      Ideal.span_le.mpr (fun G hG => hv G hG z hz)
    exact hh hF.2
  refine clip_optimized h.weight hε hε' ?_
  intro q r
  let W := fun z => min q (r*v z)
  have hl' := p.parent (by decide) h.fixed h.mobile h.fixed_nonneg h.mobile_nonneg hl
    (frame_allowed p.g_mem.1 hl ha hb) ho (w:=W) (fun _ _ => min_le_left _ _)
    (fun _ _ => min_le_right _ _)
  have hh := cap_order (by simp) h.orders hl'
  have h₀ := coeff_nonneg (B:=B.chart E) p.dim_fixed
  have h₁ := h.standard.total h.hp h.dimension ht p
  have h₂ : coeff (B.chart E) p.moving 2 ≤ Y₀ := (le_add_of_nonneg_left h₀).trans (h₁.trans hy)
  have hc := h.mobile_nonneg
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (r:ℚ)*(C*L) by positivity)
  unfold W at hh
  norm_num [Nat.factorial] at hh ⊢
  linarith only [hh,h₃]

end Scene
end Box
end Aster71
end
end

/- AsterSceneBound71 -/
section
/-! A bound for a space of sections of a smoothable hypersurface,
using the fixed and moving bounds simultaneously. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {a b c d e n m l : ℕ} {F G H : MvPolynomial Coord E}
  {u v : MvPolynomial Coord E ⧸ P}
  {V : Submodule E (MvPolynomial Coord E)}
  {U D : Submodule E (MvPolynomial Coord E ⧸ P)}

namespace Box
variable {B : Box Coord} {x : Coord → E} {s t : ℕ}
open BM

end Box

theorem Accessible.of_map {L : Type} [Field L] [Infinite L] [Algebra E L] [IsSepClosed L]
    (hp : Prime H) (hL : Prime (MvPolynomial.map (algebraMap E L) H))
    (hd : pderiv 3 H ≠ 0) : Accessible (Ideal.span {H}) := by
  have hd' : pderiv 3 (MvPolynomial.map (algebraMap E L) H) ≠ 0 := by
    rw [pderiv_map]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hd
  obtain ⟨x,hx⟩ := Projection.simple_point hL hd'
  refine ⟨Ideal.isPrime_span_singleton_of_prime hp,⟨H,hp.ne_zero,rfl⟩,L,inferInstance,inferInstance,x,?_⟩
  rw [Ideal.map_span,Set.image_singleton]
  exact hx

namespace Box
variable {B : Box Coord} {J : Type} {T : Finset J} {j : J → Coord → E} {w v : J → ℕ}
  {A C L M R Y₀ ε : ℚ}

theorem proper_of_image (h : 0 < imageDim P V) : ∃ F ∈ V, F ∉ P := by
  by_contra! h₀
  have hh : V.map (Ideal.Quotient.mkₐ E P).toLinearMap = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨F,hF,rfl⟩
    exact (Submodule.mem_bot _).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (h₀ _ hF))
  rw [imageDim,hh,finrank_bot] at h
  exact lt_irrefl _ h

namespace Scene
variable (h : Scene B H T j w A C)
include h

theorem bound [Infinite E] (hx : Accessible (Ideal.span {H}))
    (hV : V ≤ B.frame E a b)
    (ht : Mixed B (Ideal.span {H}) (a+3) (b+3) M)
    (hr : Mixed B (Ideal.span {H}) B.a B.b R)
    (hy : M ≤ Y₀) (hl : 0 ≤ L)
    (ha : ((a+3:ℕ):ℚ) ≤ L*B.a) (hb : ((b+3:ℕ):ℚ) ≤ L*B.b)
    (hε : 0 < ε) (hε' : 2*(C*L)*Y₀*((∑ z ∈ T,w z:ℕ):ℚ) ≤ ε^2)
    (hv : ∀ F ∈ V,∀ z ∈ T,F ∈ Ideal.span {H} ⊔ thick (j z) (v z)) :
    27*(coeff (B.chart E) (Ideal.span {H}) 3)^2*imageDim (Ideal.span {H}) V*(2*A)^3 ≤
      (max 0 (2*A*M + ε - ((∑ z ∈ T,v z*w z:ℕ):ℚ)))^3 := by
  rcases (Nat.eq_zero_or_pos (imageDim (Ideal.span {H}) V)) with hz|hg
  · rw [hz,Nat.cast_zero,mul_zero,zero_mul]
    exact pow_nonneg (le_max_left ..) _
  obtain ⟨F,hF,hn⟩ := proper_of_image hg
  obtain ⟨p⟩ := Moving.exists_pair (d:=2) (V:=B.augment V a b)
    h.hp h.dimension ⟨F,h.standard.includes hV hF,hn⟩
  have h₀ := h.standard.deficit hx h.dimension hV hg ht hr p
  have h₁ := h.moving p ht hy hl ha hb hε hε' hv
  have h₂ := h.fixed_nonneg
  refine (mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (2*A)^3 by positivity)).trans ?_
  rw [←mul_pow]
  exact (Odd.pow_le_pow (by decide : Odd 3)).mpr (le_max_of_le_right (by linarith only [h₁]))

end Scene
end Box
end Aster71
end
end

/- AsterSceneSingular71 -/
section
/-! Multiplicity beyond the first condition is charged to the
last partial derivative. Its two costs are smaller by one and three. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {a b c d e n m l : ℕ} {F G H : MvPolynomial Coord E}
  {u v : MvPolynomial Coord E ⧸ P}
  {V : Submodule E (MvPolynomial Coord E)}
  {U D : Submodule E (MvPolynomial Coord E ⧸ P)}

namespace Box
variable {B : Box Coord} {x : Coord → E} {s t : ℕ}
open BM

variable {J : Type} {T : Finset J} {j : J → Coord → E} {w : J → ℕ}
  {A C M : ℚ}

theorem diff_thick (i : Coord) (hh : H ∈ thick x n) :
    pderiv i H ∈ thick x (n-1) := by
  cases n with
  | zero => exact in_thick.mpr (fun _ h => by omega)
  | succ n => exact partial_thick i hh

theorem sum_extra (w : J → ℕ) (T : Finset J) :
    (2:ℚ)*((∑ z ∈ T,w z:ℕ):ℚ) ≤ 2*T.card + ((∑ z ∈ T,(w z-1)*w z:ℕ):ℚ) := by
  have h (n : ℕ) : 2*n ≤ 2 + (n-1)*n := by
    rcases n with _|n
    · decide
    rw [Nat.add_sub_cancel]
    nlinarith only [Nat.le_mul_self n]
  have h' := sum_le_sum (s:=T) (fun z _ => h (w z))
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 2] at h'
  exact_mod_cast h'

namespace Scene
variable (h : Scene B H T j w A C)
include h

theorem singular (hd : pderiv 3 H ≠ 0) (hf : H ∈ B.frame E a b)
    (hm : Mixed B (Ideal.span {H}) (a-1) (b-3) M) :
    ((∑ z ∈ T,(w z-1)*w z:ℕ):ℚ) ≤ 2*A*M := by
  apply h.proper (partial_out hd) _ hm (v:=fun z => w z-1)
    (fun z hz => Ideal.mem_sup_right (diff_thick 3 (h.orders z hz)))
  obtain ⟨h₁,h₂⟩ := B.mem_frame.mp hf
  refine B.mem_frame.mpr ⟨?_,?_⟩
  · simpa [h.standard.first] using h₁.pd 3
  simpa [h.standard.second] using h₂.pd 3

theorem total (hd : pderiv 3 H ≠ 0) (hf : H ∈ B.frame E a b)
    (hm : Mixed B (Ideal.span {H}) (a-1) (b-3) M) :
    ((∑ z ∈ T,w z:ℕ):ℚ) ≤ T.card + A*M := by
  linarith only [sum_extra w T,h.singular hd hf hm]

end Scene
end Box
end Aster71
end
end

/- AsterCensusScalar71 -/
section
/-! Exact counting formula for the scalar box. Its terms of degrees
four, three and two are independent of the residue class. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

theorem portion_step (a b : ℚ) (r : ℕ) (h : r < 6) :
    portion (a+1) (b+3) ((r+3)%6) = tri (a+1) (b+3) ((r+3)%2:ℕ) + portion a b r := by
  obtain ⟨h₁,h₂,h₃⟩ := coefficients r h
  unfold portion tri quartic
  linear_combination (a/864)*h₁ + (b/864)*h₂ + (1/864)*h₃

theorem raw_eq (h : b ≤ a) :
    (raw 1 3 a b:ℚ) = portion a b (b%6) := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hb : b < 3
    · rw [raw_start hb,slice_eq h]
      interval_cases b <;> norm_num [tri,portion,quartic,coefA,coefB,coefC] <;> ring
    obtain ⟨b,rfl⟩ : ∃ t,b=t+3 := ⟨b-3,by omega⟩
    obtain ⟨a,rfl⟩ : ∃ t,a=t+1 := ⟨a-1,by omega⟩
    rw [raw_step (by decide),Nat.cast_add,slice_eq h,ih b (by omega) (by omega)]
    rw [show (b+3)%6=(b%6+3)%6 by omega,show (b+3)%2=(b%6+3)%2 by omega]
    push_cast
    exact (portion_step a b (b%6) (by omega)).symm

theorem standard (hv : 0 < v) (hs : 6*v ≤ s) : (scalarBox s v hv hs).Standard := by
  refine ⟨?_,?_,show 3 ≤ s by omega,show 3 ≤ 6*v by omega⟩ <;> ext i <;> fin_cases i <;> rfl

theorem standardS (h : B.Standard) : B.S = four 1 := by
  rw [h.first]
  ext i
  fin_cases i <;> rfl

theorem standardT (h : B.Standard) : B.T = three 3 := by
  rw [h.second]
  ext i
  fin_cases i <;> rfl

theorem count (hb : B.Standard) (h : b ≤ a) :
    (B.count a b:ℚ) = portion a b (b%6) := by
  rw [count_raw (standardS hb) (standardT hb) (by decide),raw_eq h]

end Aster71.Census
end
end

/- AsterRayParts71 -/
section
/-! Coefficients of a translated ray and the leading two
coefficients after quotient by one equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def volume (s v b u : ℚ) := ((6*b-11*u)*v+18*u*s)*v^2/36
def mixed (s v b u a w : ℚ) := ((6*u*a+6*w*b-11*u*w)*v+12*u*w*s)*v/36

def part4 (s v : ℚ) := (24*s*v^3-11*v^4)/864
def part3 (s v a w : ℚ) := (24*a*v^3+72*s*v^2*w+252*s*v^2-44*v^3*w-94*v^3)/864
def part2 (s v a w : ℚ) :=
  (72*a*v^2*w+252*a*v^2+72*s*v*w^2+504*s*v*w+792*s*v-66*v^2*w^2-282*v^2*w-132*v^2)/864
def part1 (s v a w : ℚ) (r : ℕ) :=
  (72*a*v*w^2+504*a*v*w+792*a*v+24*s*w^3+252*s*w^2+792*s*w-44*v*w^3-282*v*w^2-264*v*w
    +s*coefA r+v*coefB r)/864
def part (s v b u : ℚ) := part2 s v 0 0 - part2 s v (-b) (-u)

theorem expand (s v a w n : ℚ) (r : ℕ) :
    portion (s*n+a) (v*n+w) r =
      part4 s v*n^4+part3 s v a w*n^3+part2 s v a w*n^2+
        part1 s v a w r*n+portion a w r := by
  unfold part4 part3 part2 part1 portion quartic
  ring

theorem third (s v b u a w : ℚ) :
    part3 s v a w - part3 s v (a-b) (w-u) = volume s v b u / 6 := by
  unfold part3 volume
  ring

theorem second (s v b u a w : ℚ) :
    part2 s v a w - part2 s v (a-b) (w-u) =
      mixed s v b u a w / 2 + part s v b u := by
  unfold part mixed part2
  ring

theorem expand_diff (s v b u a w n : ℚ) (r t : ℕ) :
    portion (s*n+a) (v*n+w) r - portion (s*n+a-b) (v*n+w-u) t =
      (volume s v b u / 6)*n^3+(mixed s v b u a w / 2 + part s v b u)*n^2 +
      ((part1 s v a w r-part1 s v (a-b) (w-u) t)*n+
       (portion a w r-portion (a-b) (w-u) t)) := by
  rw [add_sub_assoc,add_sub_assoc,expand,expand,←third s v b u a w,←second]
  ring

end Aster71.Census
end
end

/- AsterRayCubic71 -/
section
/-! The eventual two leading coefficients of a translated box
and the effect of a displacement on the quadratic term. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def Cubic (f : ℕ → ℚ) (a b : ℚ) : Prop :=
  ∃ c d : ℚ, ∀ᶠ n : ℕ in atTop,
    f n = a*(n:ℚ)^3+b*(n:ℚ)^2+(c*n+d)

theorem Cubic.leading {f : ℕ → ℚ} {a b : ℚ} (h : Cubic f a b) : Peak f 3 a := by
  obtain ⟨c,d,h⟩ := h
  have h₂ := ((Peak.linear.power 2).scal b).sum ((Peak.line c d).pad (by decide : 1<2))
  have h₃ := ((Peak.linear.power 3).scal a).sum (h₂.pad (by decide : 2<3))
  simp only [one_pow,mul_one,add_zero] at h₃
  refine h₃.replace ?_
  filter_upwards [h] with n hn
  rw [hn,add_assoc]

theorem Cubic.diff {f g : ℕ → ℚ} {a b c : ℚ} (h : Cubic f a b) (h' : Cubic g a c) :
    Peak (fun n => f n-g n) 2 (b-c) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨r,s,h'⟩ := h'
  have h₂ := ((Peak.linear.power 2).scal (b-c)).sum
    ((Peak.line (p-r) (q-s)).pad (by decide : 1<2))
  simp only [one_pow,mul_one,add_zero] at h₂
  refine h₂.replace ?_
  filter_upwards [h,h'] with n hn hn'
  rw [hn,hn']
  ring

theorem sub_mod (hk : 6 ∣ k) (hu : u ≤ k+w) : (k+w-u)%6 = (w+5*u)%6 := by
  have h₀ : k%6=0 := Nat.mod_eq_zero_of_dvd hk
  have h₁ : k+w-u+6*u=k+(w+5*u) := by omega
  rw [←Nat.add_mul_mod_self_left (k+w-u) 6 u,h₁,Nat.add_mod,h₀,zero_add,Nat.mod_mod]

structure Room (B : Box Coord) : Prop extends B.Standard where
  flat : B.b < B.a
  even : 6 ∣ B.b

theorem Room.fit (hr : Room B) (w b u : ℕ) :
    ∀ᶠ n : ℕ in atTop, b ≤ B.a*n ∧ u ≤ B.b*n ∧ B.b*n+w+b ≤ B.a*n := by
  filter_upwards [eventually_ge_atTop (w+b+u)] with n hn
  have hv := Nat.mul_le_mul_right n (show 1 ≤ B.b from le_trans (by decide) hr.vertical)
  have hs := Nat.mul_le_mul_right n hr.flat
  rw [one_mul] at hv
  change (B.b+1)*n ≤ B.a*n at hs
  rw [add_mul,one_mul] at hs
  omega

end Aster71.Census
end
end

end
end UnitArc017

section UnitBevelGridThree
-- ListGraph01
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 50000

section

noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open Koala73.Slices.Orbit
open scoped Classical

structure ListFamily where
  r : I → K
  g : Decoders
  labels : Finset K
  many : 1 < labels.card
  mass : ∀ z ∈ labels, 178344 ≤ (marks r (g z)).card
  degree : ∀ {z}, z ∈ labels → (g z).natDegree ≤ 131075
  inj : Set.InjOn g (labels : Set K)

namespace ListFamily
variable (f : ListFamily) {z y : K} {i : I}

theorem distinct (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    f.g z ≠ f.g y := fun h => hne (f.inj hz hy h)

def hits (z : K) := marks f.r (f.g z)
def misses (z : K) := (f.hits z)ᶜ

theorem mem_hits : i ∈ f.hits z ↔ eval (P1.node i) (f.g z) = f.r i := by
  simp only [hits, marks, mem_filter, mem_univ, true_and]

theorem mem_misses : i ∈ f.misses z ↔ eval (P1.node i) (f.g z) ≠ f.r i := by
  rw [misses, mem_compl, mem_hits]

theorem size_misses (hz : z ∈ f.labels) : (f.misses z).card ≤ 83800 := by
  have hh : 178344 ≤ (f.hits z).card := f.mass z hz
  rw [misses, card_compl, IRSProfile.card_index]
  omega

theorem pair_hits (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    (f.hits z ∩ f.hits y).card ≤ 131075 := by
  have h : (f.hits z ∩ f.hits y).card ≤ (f.g z - f.g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (f.distinct hz hy hne)) P1.node.injective.injOn
    intro i hi
    rw [eval_sub, f.mem_hits.mp (mem_inter.mp hi).1,
      f.mem_hits.mp (mem_inter.mp hi).2, sub_self]
  exact h.trans ((natDegree_sub_le ..).trans (max_le (f.degree hz) (f.degree hy)))

theorem pair : ∃ z ∈ f.labels, ∃ y ∈ f.labels, z ≠ y := by
  exact Finset.one_lt_card.mp f.many

end ListFamily

section SiteProduct

variable {E J : Type} [Field E] (x : J → E) (s : Finset J)

end SiteProduct

namespace ListFamily

variable (f : ListFamily) {z : K}

def missLoc (z : K) : Polynomial K := locator P1.node (f.misses z)

theorem miss_ne (z : K) : f.missLoc z ≠ 0 := locator_ne _ _

theorem miss_eval (z : K) (i : I) :
    eval (P1.node i) (f.missLoc z) = 0 ↔ i ∈ f.misses z :=
  locator_eval P1.node _ P1.node.injective i

theorem miss_degree (hz : z ∈ f.labels) : (f.missLoc z).natDegree ≤ 83800 := by
  rw [missLoc, locator_degree]
  exact f.size_misses hz

theorem interpolate (z : K) (i : I) :
    eval (P1.node i) (f.g z * f.missLoc z) = f.r i * eval (P1.node i) (f.missLoc z) := by
  rw [eval_mul]
  by_cases h : i ∈ f.misses z
  · rw [(f.miss_eval z i).mpr h, mul_zero, mul_zero]
  · rw [not_not.mp (mt f.mem_misses.mpr h)]

end ListFamily

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

namespace ListFamily

variable (f : ListFamily) {z y : K}

theorem fits (hz : z ∈ f.labels) :
    Fit 131076 214876 (f.g z*f.missLoc z) (f.missLoc z) := by
  have h := f.miss_degree hz
  refine ⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
  have := f.degree hz
  omega

theorem fits_matches (z : K) :
    Matches P1.node f.r univ (f.g z*f.missLoc z) (f.missLoc z) :=
  fun i _ => f.interpolate z i

theorem independent (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    f.g z*f.missLoc z * f.missLoc y - f.missLoc z * (f.g y*f.missLoc y) ≠ 0 := by
  rw [show f.g z*f.missLoc z * f.missLoc y - f.missLoc z * (f.g y*f.missLoc y) =
    (f.g z - f.g y)*f.missLoc z*f.missLoc y by ring]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (f.distinct hz hy hne)) (f.miss_ne z))
    (f.miss_ne y)

structure Basis extends Duo P1.node f.r univ 131076 where
  d : ℕ
  leftSize : a + d = 196610
  rightSize : b = 196610 + d
  range : d ≤ 18266

theorem basis : Nonempty f.Basis := by
  obtain ⟨b,hle⟩ := Duo.ordered P1.node f.r univ 131076
  obtain ⟨z,hz,y,hy,hne⟩ := f.pair
  have bound := b.bound P1.node.injective (f.fits_matches z) (f.fits hz)
    (f.fits_matches y) (f.fits hy) (f.independent hz hy hne)
  have ht := b.sum
  rw [card_univ, IRSProfile.card_index] at ht
  exact ⟨⟨b,b.b-196610,by omega,by omega, by omega⟩⟩

theorem one_simple_root {i : I} (hi : i ∈ f.misses z) :
    ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣ f.missLoc z := by
  exact locator_simple P1.node _ P1.node.injective hi

theorem simple_defect {i : I} (hi : i ∈ f.misses z) :
    ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣
      f.g z * f.missLoc z - C (f.r i) * f.missLoc z := by
  intro hd
  rw [← sub_mul] at hd
  have hpr := prime_X_sub_C (P1.node i)
  have hn : ¬ Polynomial.X-C (P1.node i) ∣ f.g z-C (f.r i) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_eq_zero]
    exact f.mem_misses.mp hi
  obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr ((f.miss_eval z i).mpr hi)
  rw [hT, mul_left_comm, mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
  have hc := (hpr.dvd_or_dvd hd).resolve_left hn
  apply f.one_simple_root hi
  rw [hT]
  exact mul_dvd_mul_left _ hc

end ListFamily

namespace ListFamily.Basis

variable {f : ListFamily} (b : f.Basis) {z : K}

structure Locator (z : K) where
  L : Polynomial K
  M : Polynomial K
  smallL : Small b.a 214876 L
  smallM : Small b.b 214876 M
  numerator : f.g z * f.missLoc z = L*b.P + M*b.R
  denominator : f.missLoc z = L*b.Q + M*b.S

theorem exists_locator (hz : z ∈ f.labels) : Nonempty (b.Locator z) := by
  obtain ⟨L,M,hL,hM,hp,hq⟩ :=
    b.solve P1.node.injective (f.fits_matches z) (f.fits hz)
  exact ⟨⟨L,M,hL,hM,hp,hq⟩⟩

namespace Locator
variable {b} (h : b.Locator z)

theorem at_miss {i : I} (hi : i ∈ f.misses z) :
    eval (P1.node i) h.L ≠ 0 ∨ eval (P1.node i) h.M ≠ 0 := by
  by_contra! hn
  have hl := dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
  have hm := dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
  have hb (P Q : Polynomial K) (hv : Matches P1.node f.r univ P Q) :
      (Polynomial.X-C (P1.node i)) ∣ P-C (f.r i)*Q := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_mul, eval_C, hv i (mem_univ _), sub_self]
  apply f.simple_defect hi
  rw [h.numerator,h.denominator, show h.L*b.P + h.M*b.R -
      C (f.r i)*(h.L*b.Q + h.M*b.S) =
      h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
  exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))

end Locator
end ListFamily.Basis
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E : Type} [Field E] {f : ListFamily} {z : K} {b : f.Basis}

variable (ρ : K →+* E) (u : E) (P Q : Polynomial K)

namespace ListFamily

def hitLoc (f : ListFamily) (z : K) := locator P1.node (f.hits z)

theorem cover (f : ListFamily) (z : K) :
    f.missLoc z * f.hitLoc z = locator P1.node univ := by
  unfold missLoc hitLoc locator misses
  rw [mul_comm]
  exact prod_mul_prod_compl _ _

namespace Basis.Locator

variable (l : b.Locator z)

theorem splitL : b.P - f.g z * b.Q = f.hitLoc z * l.M := by
  apply mul_left_cancel₀ (f.miss_ne z)
  rw [← mul_assoc,f.cover,← b.det]
  linear_combination b.P * l.denominator - b.Q * l.numerator

theorem splitR : b.R - f.g z * b.S = f.hitLoc z * (-l.L) := by
  apply mul_left_cancel₀ (f.miss_ne z)
  rw [← mul_assoc,f.cover,← b.det]
  linear_combination b.R * l.denominator - b.S * l.numerator

theorem heightM : l.M.natDegree + b.d ≤ 18266 := by
  have := b.rightSize
  rcases l.smallM with h|h
  · rw [h,natDegree_zero,zero_add]
    exact b.range
  omega

theorem heightL : l.L.natDegree ≤ 18266 + b.d := by
  have := b.leftSize
  rcases l.smallL with h|h
  · rw [h,natDegree_zero]
    omega
  omega

theorem miss_proportional {i : I} (hi : i ∈ f.misses z) :
    ∃ c : K, c ≠ 0 ∧ eval (P1.node i) l.M = c * eval (P1.node i) b.Q ∧
      -eval (P1.node i) l.L = c * eval (P1.node i) b.S := by
  let a := P1.node i
  have hid : eval a l.L * eval a b.Q + eval a l.M * eval a b.S = 0 := by
    have h := (f.miss_eval z i).mpr hi
    rw [l.denominator,eval_add,eval_mul,eval_mul] at h
    exact h
  have hne := l.at_miss hi
  rcases b.clean P1.node.injective (mem_univ i) with h|h
  · have hm : eval a l.M ≠ 0 := by
      intro h0
      rw [h0,zero_mul,add_zero] at hid
      exact hne.elim (fun h' => h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h' => h' h0)
    refine ⟨eval a l.M / eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff h]
    rw [neg_mul]
    exact (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
  · have hl : eval a l.L ≠ 0 := by
      intro h0
      rw [h0,zero_mul,zero_add] at hid
      exact hne.elim (fun h' => h' h0) (fun h' => h' ((mul_eq_zero.mp hid).resolve_right h))
    refine ⟨-eval a l.L / eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
      (div_mul_cancel₀ _ h).symm⟩
    rw [div_mul_eq_mul_div,eq_div_iff h,neg_mul]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)

end Basis.Locator
end ListFamily
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F]
  {f : ListFamily} {b : f.Basis} {z : K} {ι : K →+* E} {u : E}
  {ρ : E →+* F} {s : Finset I} {g : Duo P1.node f.r s 131076}
  {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)}
  {j : σ → E} {A B : Polynomial F} {n t y a k m : ℕ}

namespace ListFamily.Basis

def Sample (b : f.Basis) (ι : K →+* E) (u : E) (D : MvPolynomial σ E)
    (V W : Polynomial (MvPolynomial σ E)) (n : ℕ) (z : K) (j : σ → E) : Prop :=
  Presents (MvPolynomial.eval j) D V W
    (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n

theorem Sample.present (h : b.Sample ι u D V W n z j) (l : b.Locator z) :
    Presents (MvPolynomial.eval j) D V W
      (translate ι u (f.hitLoc z)*translate ι u l.M)
      (translate ι u (f.hitLoc z)*translate ι u (-l.L)) n := by
  rw [←translate_mul,←translate_mul,←l.splitL,←l.splitR]
  exact h

theorem Locator.short (l : b.Locator z) (ι : K →+* E) (u : E) (hy : b.d ≤ y) :
    Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+18266) := by
  constructor
  · rw [translate_degree]
    have := l.heightM
    omega
  rw [translate_degree,natDegree_neg]
  have := l.heightL
  omega

theorem Sample.square (h : b.Sample ι u D V W n z j) (hz : z ∈ f.labels)
    {δ : ℕ} (hδ : 18266=δ) (hy : δ ≤ y) (hn : 2*y ≤ n) :
    (Aster71.square V W (y+b.d) (y-b.d)).det ∈ thick j (y-δ) := by
  let l : b.Locator z := Classical.choice (b.exists_locator hz)
  have hb : b.d ≤ δ := b.range.trans_eq hδ
  have hd := hb.trans hy
  have hs := l.short ι u hd
  rw [hδ] at hs
  exact basic_order (Sample.present h l) hn hb hy hs

theorem Locator.matched (l : b.Locator z)
    (r : (b.shift ι u).Residual (g.shift ι u) ρ A B t)
    {i : I} (hi : i ∈ s) (hm : i ∈ f.misses z) :
    ∃ c : E, c ≠ 0 ∧
      eval (ρ (nodeAt ι u i)) ((translate ι u l.M).map ρ*A + (translate ι u (-l.L)).map ρ*B) =
        ρ c * eval (ρ (nodeAt ι u i)) (r.scalar i) := by
  obtain ⟨c,hc,hM,hL⟩ := l.miss_proportional hm
  have hne : eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ) ≠ 0 := by
    intro he
    exact (mem_compl.mp ((locator_eval _ _ (nodeAt_inj ι u) _).mp he)) hi
  refine ⟨ι c * eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ),
    mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hc) hne,?_⟩
  rw [map_mul,mul_assoc]
  refine Eq.trans ?_ (congrArg (ρ (ι c) * ·) (r.at_site i))
  change _ = ρ (ι c) * eval (ρ (nodeAt ι u i))
    ((translate ι u b.Q).map ρ*A + (translate ι u b.S).map ρ*B)
  simp only [eval_add,eval_mul,eval_map_apply,nodeAt,translate_eval,eval_neg,hM,hL,map_mul]
  ring

end ListFamily.Basis
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : ListFamily} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

structure ListGeneric (b : f.Basis) (ι : K →+* E) (u : E)
    (φ : MvPolynomial σ E →+* F) (ρ : E →+* F)
    (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E))
    (V W : Polynomial F) (v : F) (n : ℕ) : Prop where
  coeff : ∀ y, φ (MvPolynomial.C y) = ρ y
  fresh : ∀ i, nodeAt ι u i ≠ 0
  moving : ∀ c, v ≠ ρ c
  presents : Presents φ D P Q V W n
  left : eval 0 V = eval 0 ((b.shift ι u).P.map ρ) - v*eval 0 ((b.shift ι u).Q.map ρ)
  right : eval 0 W = eval 0 ((b.shift ι u).R.map ρ) - v*eval 0 ((b.shift ι u).S.map ρ)

namespace ListGeneric
variable (h : ListGeneric b ι u φ ρ D P Q V W v n)

include h in
theorem liveL : ¬ Polynomial.X ∣ V := by
  refine moving_first h.moving ?_ h.left
  intro hq hp
  have H := (b.shift ι u).unit_at_zero h.fresh
  apply H
  rw [hp,hq,zero_mul,zero_mul,sub_zero]

include h in
theorem liveR : ¬ Polynomial.X ∣ W := by
  refine moving_first h.moving ?_ h.right
  intro hs hr
  have H := (b.shift ι u).unit_at_zero h.fresh
  apply H
  rw [hs,hr,mul_zero,mul_zero,sub_zero]

end ListGeneric
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F]
  {f : ListFamily} {b : f.Basis} {z : K} {ι : K →+* E} {u : E}
  {ρ : E →+* F} {s : Finset I} {g : Duo P1.node f.r s 131076}
  {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {A B : Polynomial F} {n t y x : ℕ}

namespace ListFamily.Basis

def saving (b : f.Basis) (z : K) : ℕ :=
  min (18266-b.d) (min 5000 ((f.hits z).card-178344))

def heightDiscount (b : f.Basis) (z : K) := 18266-b.saving z

theorem smallLocator (b : f.Basis) (hz : z ∈ f.labels) (ι : K →+* E) (u : E)
    (hy : b.d ≤ y) :
    ∃ l : b.Locator z, Short (translate ι u l.M) (translate ι u (-l.L))
      (y+b.d) (y-b.d) (y+b.heightDiscount z) := by
  have hmass : 178344 ≤ (f.hits z).card := f.mass z hz
  have hmiss : (f.missLoc z).natDegree + (f.hits z).card = 262144 := by
    rw [ListFamily.missLoc, locator_degree, ListFamily.misses, card_compl, IRSProfile.card_index]
    have h : (f.hits z).card ≤ 262144 := by rw [← IRSProfile.card_index]; exact card_le_univ _
    omega
  have hfit : Fit 131076 (214876-b.saving z) (f.g z*f.missLoc z) (f.missLoc z) := by
    have hd := f.degree hz
    unfold saving
    exact ⟨natDegree_mul_le.trans (by omega),.inr (by omega)⟩
  obtain ⟨L,M,hL,hM,hp,hq⟩ := b.solve P1.node.injective (f.fits_matches z) hfit
  have hL' : Small b.a 214876 L := hL.imp_right (fun h => h.trans (Nat.sub_le ..))
  have hM' : Small b.b 214876 M := hM.imp_right (fun h => h.trans (Nat.sub_le ..))
  let l : b.Locator z := ⟨L,M,hL',hM',hp,hq⟩
  refine ⟨l,?_,?_⟩
  · rw [translate_degree]
    dsimp only [l,heightDiscount]
    have := b.rightSize
    have hr := b.range
    unfold Small at hM
    have hs : b.saving z ≤ 18266-b.d := min_le_left ..
    generalize b.saving z = k at hs hM ⊢
    rcases hM with e|e
    · rw [e,natDegree_zero];omega
    omega
  · rw [translate_degree,natDegree_neg]
    dsimp only [l,heightDiscount]
    have := b.leftSize
    unfold Small at hL
    have hs : b.saving z ≤ 18266-b.d := min_le_left ..
    generalize b.saving z = k at hs hL ⊢
    rcases hL with e|e
    · rw [e,natDegree_zero];omega
    omega

theorem rectangular_witness
    (r : (b.shift ι u).Residual (g.shift ι u) ρ A B t)
    (hnz : ∀ i, nodeAt ι u i ≠ 0)
    (hx : b.d ≤ x) (hxy : x < y) (hy : 18266 ≤ y) (hn : 2*y ≤ n)
    (e : (Fin (x+y) ⊕ Fin (y-x)) ≃ Col (y+b.d) (y-b.d))
    (h : Common φ ρ e D V W A B) {i : I} (hi : i ∈ s) :
    ∃ P, φ P ≠ 0 ∧ Cost D V W n (x*x-b.d*b.d+2*x+(y-x)*(t+1)) P ∧
      ∀ z ∈ f.labels, ∀ j, b.Sample ι u D V W n z j →
        Near φ j (if i ∈ f.hits z then x-b.heightDiscount z else y-b.heightDiscount z) P := by
  obtain ⟨L,M,hLM⟩ := r.make hnz i (t+(y-x))
  let v := nodeAt ι u i
  have hd : b.d ≤ y := hx.trans hxy.le
  refine ⟨witness e D V W t L M v,h.proper _ _ _ _ (r.scalar_cap i) (r.live hi) hLM,
    ?_,fun z hz j hj => ?_⟩
  · intro w c hD hB
    have hw := hB.witness hD e L M v (d:=b.d) (x:=x) (t:=t)
      (by omega) (by omega) (by omega) hx (by omega)
    rw [←add_mul] at hw
    have he : tariff b.d x (y-x) t+(x+y) = x*x-b.d*b.d+2*x+(y-x)*(t+1) := by
      rw [tariff,mul_add (y-x) t 1,mul_one]
      omega
    rwa [he] at hw
  obtain ⟨l,ht⟩ := b.smallLocator hz ι u hd
  have hy0 : b.heightDiscount z ≤ y := (Nat.sub_le ..).trans hy
  have hh := hj.present l
  generalize hδ : b.heightDiscount z = δ at ht hy0 ⊢
  split_ifs with hm
  · apply Ideal.mem_sup_right
    by_cases hl : δ ≤ x
    · exact witness_at_hit L M v hh (by omega) ht (by omega)
    rw [show x-δ=0 by omega]
    exact in_thick.mpr fun _ h' => (Nat.not_lt_zero _ h').elim
  have hm' : i ∈ f.misses z := mem_compl.mpr hm
  obtain ⟨c,hc,hvalue⟩ := l.matched r hi hm'
  exact h.at_miss L M _ _ _ v _ (r.scalar_cap i) hLM hh (by omega) ht (by omega) hc hvalue

end ListFamily.Basis
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : ListFamily} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n c : ℕ} {w : σ → ℕ}

namespace ListFamily.Basis

def sourceL (b : f.Basis) (ι : K →+* E) (u : E)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  defect D G n (translate ι u b.P) (translate ι u b.Q)

def sourceR (b : f.Basis) (ι : K →+* E) (u : E)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  defect D G n (translate ι u b.R) (translate ι u b.S)

theorem source_budget (b : f.Basis) (ι : K →+* E) (u : E)
    (hD : WeightCap w c D) (hG : ∀ i < n, WeightCap w (i*c+c) (G i)) :
    Budget w c c n (b.sourceL ι u D G n) (b.sourceR ι u D G n) :=
  ⟨defect_cap hD hG _ _,defect_cap hD hG _ _⟩

theorem source_sample (b : f.Basis) (ι : K →+* E) (u : E) (z : K) {j : σ → E}
    (hD : MvPolynomial.eval j D ≠ 0)
    (hG : ∀ i < n, MvPolynomial.eval j (G i) =
      (MvPolynomial.eval j D)^i * (translate ι u (f.g z)).coeff i) :
    b.Sample ι u D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n z j := by
  have H (P Q : Polynomial K) (i : ℕ) (hi : i < n) :
      MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
      (MvPolynomial.eval j D)^i * (translate ι u (P-f.g z*Q)).coeff i := by
    have hh := defect_eval (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c => MvPolynomial.eval_C c) hG
      (translate ι u P) (translate ι u Q) i hi
    rw [Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
      ←translate_mul,←translate_sub] at hh
    exact hh
  exact ⟨hD,H _ _,H _ _⟩

end ListFamily.Basis
end Aster71
end
end
end UnitBevelGridThree

section UnitBevelLoss
-- ListGraph02
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

section

namespace Aster71

structure ListRate where
  lo : ℕ
  hi : ℕ
  x : ℕ
  c : ℕ
  surface : ℕ
  graph : ℕ
  alpha : ℕ
  beta : ℕ
  cross : ℕ

namespace ListRate

def wt (r : ListRate) (d : ℕ) := r.x*r.x + 2*r.x - d*d

def Good (r : ListRate) : Prop :=
    r.lo ≤ r.hi ∧ r.hi ≤ 18266 ∧
    31008 ≤ r.x ∧ r.x ≤ 36798 ∧
    95000 ≤ r.c ∧ r.c+2 ≤ 114500 ∧
    49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧ r.c ≤ r.cross ∧
    18266 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65534 ∧
    r.alpha + r.beta + 2 = r.c ∧
    r.alpha*r.alpha+2*r.alpha+10 ≤ r.c*(r.alpha-18266)+r.lo*r.lo ∧
    r.beta*r.beta+2*r.beta+10 ≤ r.c*(r.beta-18266)+r.lo*r.lo ∧
    65532+r.hi ≤ r.cross ∧ r.cross ≤ 262144 ∧
    (r.cross=262144 ∨ (r.hi ≤ 13500 ∧ r.cross=178344+(65532+r.hi))) ∧
    (r.alpha+r.hi+2)*r.cross ≤ r.c*(65532+r.hi) ∧
    r.wt r.lo < r.surface*(r.x-18266) ∧
    r.wt r.lo + 1600010 ≤ r.graph*(r.x-18266) ∧
    (r.c+1)*r.surface+114500 < 7500000000 ∧
    (r.c+1)*r.graph*r.graph ≤ 518600000000000 ∧
    (r.x+r.hi+2)*1000000 + r.wt r.lo ≤ 51000000000 ∧
    r.wt r.lo + 21000000 ≤ (r.x-18266)*(r.surface+1190) ∧
    (r.c+1)*(r.surface+1190) ≤ 89000^2 ∧ r.surface ≤ 74786

instance (r : ListRate) : Decidable r.Good := by unfold Good; infer_instance

def chain : ℕ → List ListRate → Bool
  | l, [] => decide (18266 < l)
  | l, r :: rs => decide (r.lo = l ∧ r.Good) && chain (r.hi+1) rs

theorem from_chain {d l : ℕ} {rs : List ListRate}
    (h : chain l rs = true) (h₁ : l ≤ d) (h₂ : d ≤ 18266) :
    ∃ r : ListRate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi := by
  induction rs generalizing l with
  | nil =>
    simp [chain] at h
    omega
  | cons r rs ih =>
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hl,hr⟩,ht⟩
    by_cases h' : d ≤ r.hi
    · exact ⟨r,hr,hl.symm ▸ h₁,h'⟩
    · exact ih ht (by omega)

private def table : List ListRate := [
  ⟨0,2266,36576,96899,73069,73156,24422,72475,246142⟩,
  ⟨2267,2837,36435,97652,72786,72874,24222,73428,246713⟩,
  ⟨2838,3159,36355,98083,72625,72713,24112,73969,247035⟩,
  ⟨3160,3372,36302,98370,72518,72607,24040,74328,247248⟩,
  ⟨3373,3527,36263,98583,72440,72529,23989,74592,247403⟩,
  ⟨3528,3646,36233,98744,72381,72470,23949,74793,247522⟩,
  ⟨3647,3741,36209,98875,72333,72422,23918,74955,247617⟩,
  ⟨3742,3817,36190,98979,72294,72383,23893,75084,247693⟩,
  ⟨3818,3882,36174,99069,72262,72351,23872,75195,247758⟩,
  ⟨3883,3937,36160,99145,72234,72323,23854,75289,247813⟩,
  ⟨3938,3985,36148,99210,72210,72299,23838,75370,247861⟩,
  ⟨3986,4026,36137,99268,72188,72278,23825,75441,247902⟩,
  ⟨4027,4064,36128,99321,72170,72259,23813,75506,247940⟩,
  ⟨4065,4098,36119,99368,72153,72242,23802,75564,247974⟩,
  ⟨4099,4128,36112,99409,72137,72227,23792,75615,248004⟩,
  ⟨4129,4156,36105,99447,72123,72213,23783,75662,248032⟩,
  ⟨4157,4181,36098,99482,72110,72200,23775,75705,248057⟩,
  ⟨4182,4206,36092,99517,72098,72188,23767,75748,248082⟩,
  ⟨4207,4229,36086,99550,72087,72176,23760,75788,248105⟩,
  ⟨4230,4250,36081,99579,72076,72165,23753,75824,248126⟩,
  ⟨4251,4271,36076,99608,72066,72155,23746,75860,248147⟩,
  ⟨4272,4290,36071,99634,72055,72145,23740,75892,248166⟩,
  ⟨4291,4309,36066,99660,72046,72136,23734,75924,248185⟩,
  ⟨4310,4325,36062,99683,72037,72127,23729,75952,248201⟩,
  ⟨4326,4341,36058,99706,72029,72119,23724,75980,248217⟩,
  ⟨4342,4357,36054,99728,72022,72111,23719,76007,248233⟩,
  ⟨4358,4372,36050,99749,72014,72104,23714,76033,248248⟩,
  ⟨4373,4388,36046,99771,72006,72096,23709,76060,248264⟩,
  ⟨4389,4403,36042,99792,71998,72088,23704,76086,248279⟩,
  ⟨4404,4416,36039,99810,71991,72081,23700,76108,248292⟩,
  ⟨4417,4429,36036,99829,71984,72075,23696,76131,248305⟩,
  ⟨4430,4442,36032,99847,71978,72068,23692,76153,248318⟩,
  ⟨4443,4454,36029,99863,71971,72062,23688,76173,248330⟩,
  ⟨4455,4467,36026,99882,71965,72056,23684,76196,248343⟩,
  ⟨4468,4480,36023,99901,71959,72049,23680,76219,248356⟩,
  ⟨4481,4493,36019,99919,71952,72042,23676,76241,248369⟩,
  ⟨4494,4505,36016,99935,71946,72036,23672,76261,248381⟩,
  ⟨4506,4518,36013,99954,71940,72030,23668,76284,248394⟩,
  ⟨4519,4531,36010,99972,71933,72023,23664,76306,248407⟩,
  ⟨4532,4543,36007,99988,71926,72017,23660,76326,248419⟩,
  ⟨4544,4556,36003,100007,71920,72010,23656,76349,248432⟩,
  ⟨4557,4569,36000,100026,71914,72004,23652,76372,248445⟩,
  ⟨4570,4582,35997,100044,71907,71997,23648,76394,248458⟩,
  ⟨4583,4597,35993,100064,71900,71990,23643,76419,248473⟩,
  ⟨4598,4610,35990,100083,71892,71983,23639,76442,248486⟩,
  ⟨4611,4625,35986,100103,71886,71976,23634,76467,248501⟩,
  ⟨4626,4639,35982,100124,71878,71968,23630,76492,248515⟩,
  ⟨4640,4654,35979,100144,71870,71961,23625,76517,248530⟩,
  ⟨4655,4670,35975,100167,71862,71953,23620,76545,248546⟩,
  ⟨4671,4687,35970,100192,71854,71944,23615,76575,248563⟩,
  ⟨4688,4706,35966,100218,71845,71935,23609,76607,248582⟩,
  ⟨4707,4725,35961,100245,71835,71925,23603,76640,248601⟩,
  ⟨4726,4745,35956,100274,71825,71915,23597,76675,248621⟩,
  ⟨4746,4767,35950,100304,71814,71904,23590,76712,248643⟩,
  ⟨4768,4789,35945,100335,71802,71893,23583,76750,248665⟩,
  ⟨4790,4812,35939,100368,71790,71881,23576,76790,248688⟩,
  ⟨4813,4838,35932,100405,71778,71868,23568,76835,248714⟩,
  ⟨4839,4864,35925,100442,71763,71854,23560,76880,248740⟩,
  ⟨4865,4893,35918,100483,71749,71840,23551,76930,248769⟩,
  ⟨4894,4925,35910,100528,71733,71824,23541,76985,248801⟩,
  ⟨4926,4960,35901,100578,71716,71806,23530,77046,248836⟩,
  ⟨4961,4998,35891,100633,71697,71786,23519,77112,248874⟩,
  ⟨4999,5040,35881,100693,71676,71765,23506,77185,248916⟩,
  ⟨5041,5088,35869,100760,71653,71741,23491,77267,248964⟩,
  ⟨5089,5142,35855,100839,71626,71713,23475,77362,249018⟩,
  ⟨5143,5204,35839,100927,71596,71682,23456,77469,249080⟩,
  ⟨5205,5276,35821,101029,71560,71645,23434,77593,249152⟩,
  ⟨5277,5360,35799,101151,71519,71602,23409,77740,249236⟩,
  ⟨5361,5461,35774,101297,71469,71551,23379,77916,249337⟩,
  ⟨5462,5583,35743,101471,71409,71489,23342,78127,249459⟩,
  ⟨5584,5733,35704,101690,71334,71412,23298,78390,249609⟩,
  ⟨5734,5925,35655,101970,71240,71314,23242,78726,249801⟩,
  ⟨5926,6178,35591,102341,71115,71185,23169,79170,250054⟩,
  ⟨6179,6525,35502,102851,70943,71008,23070,79779,250401⟩,
  ⟨6526,7027,35374,103600,70695,70751,22931,80667,250903⟩,
  ⟨7028,7808,35174,104782,70308,70351,22723,82057,251684⟩,
  ⟨7809,9160,34828,106873,69640,69659,22385,84486,253036⟩,
  ⟨9161,11189,34120,109843,68277,68243,21848,87993,255065⟩,
  ⟨11190,13500,32759,112715,65670,65522,21109,91604,257376⟩,
  ⟨13501,14846,31008,114498,61617,64000,20259,94237,262144⟩,
  ⟨14847,15755,31008,114498,58623,64000,19747,94749,262144⟩,
  ⟨15756,16410,31008,114498,56439,64000,19378,95118,262144⟩,
  ⟨16411,16902,31008,114498,54786,64000,19101,95395,262144⟩,
  ⟨16903,17282,31008,114498,53499,64000,18887,95609,262144⟩,
  ⟨17283,17582,31008,114498,52480,64000,18718,95778,262144⟩,
  ⟨17583,17823,31008,114497,51659,64000,18582,95913,262144⟩,
  ⟨17824,18019,31008,114498,50989,64000,18472,96024,262144⟩,
  ⟨18020,18178,31008,114497,50438,64000,18382,96113,262144⟩,
  ⟨18179,18266,31008,114421,49986,64000,18308,96111,262144⟩]

private theorem table_ok : chain 0 table = true := by decide +kernel

theorem exists_good {d : ℕ} (hd : d ≤ 18266) :
    ∃ r : ListRate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi :=
  from_chain table_ok (Nat.zero_le d) hd

structure Valid (r : ListRate) (d : ℕ) : Prop where
  good : r.Good
  left : r.lo ≤ d
  right : d ≤ r.hi

theorem valid {d : ℕ} (hd : d ≤ 18266) : ∃ r : ListRate, r.Valid d := by
  obtain ⟨r,hr,h₁,h₂⟩ := exists_good hd
  exact ⟨r,hr,h₁,h₂⟩

namespace Valid

variable {r : ListRate} {d : ℕ} (h : r.Valid d)

include h in
theorem bounds :
    d ≤ 18266 ∧ 31008 ≤ r.x ∧ r.x ≤ 36798 ∧
    95000 ≤ r.c ∧ r.c+1 ≤ 114500 ∧ 49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧
    18266 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65534 ∧
    r.alpha + r.beta + 2 = r.c := by
  obtain ⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩ := h.good
  exact ⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩

include h in
theorem charges :
    r.wt d < r.surface*(r.x-18266) ∧
    r.wt d + 1600010 ≤ r.graph*(r.x-18266) ∧
    (r.c+1)*r.surface+114500 < 7500000000 ∧
    (r.c+1)*r.graph*r.graph ≤ 518600000000000 ∧
    (r.x+d+2)*1000000 + r.wt d ≤ 51000000000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5,_⟩ := h.good
  have hw : r.wt d ≤ r.wt r.lo :=
    Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
  have hr : r.x + d + 2 ≤ r.x + r.hi + 2 :=
    Nat.add_le_add_right (Nat.add_le_add_left h.right _) _
  exact ⟨lt_of_le_of_lt hw h1,(Nat.add_le_add_right hw _).trans h2,h3,h4,
    (Nat.add_le_add (Nat.mul_le_mul_right 1000000 hr) hw).trans h5⟩

include h in
theorem determinant {y : ℕ} (ha : r.alpha ≤ y) (hb : y ≤ r.beta) :
    y*y + 2*y + 10 ≤ r.c*(y-18266) + d*d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩ := h.good
  have h2 := Nat.mul_le_mul h.left h.left
  have h4 : r.c*18266 + r.c*(y-18266) = r.c*y := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h5 : r.c*18266 + r.c*(r.alpha-18266) = r.c*r.alpha := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h6 : y*y + r.alpha*r.beta ≤ y*r.alpha + y*r.beta := by
    have hm := Nat.mul_le_mul_left (r.beta-y) ha
    rw [Nat.sub_mul,Nat.sub_mul] at hm
    have h₁ := Nat.mul_le_mul_right r.alpha hb
    have h₂ := Nat.mul_le_mul_right y hb
    rw [mul_comm r.beta r.alpha] at h₁ hm
    rw [mul_comm r.beta y] at h₂ hm
    omega
  have h7 : r.c*y = y*r.alpha+y*r.beta+2*y := by rw [← he]; ring
  have h8 : r.c*r.alpha = r.alpha*r.alpha + r.alpha*r.beta + 2*r.alpha := by rw [← he]; ring
  omega

end Valid
end ListRate
end Aster71
end

section

noncomputable section

namespace Aster71.ListRate

private theorem interpolate_price {m c H h u t μ : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hcm : c ≤ m) (hh : h ≤ H)
    (hμ : h ≤ m*μ) (hprice : (u+H-t)*m ≤ c*H) :
    u+h-t ≤ c*μ := by
  apply le_of_mul_le_mul_right _ hm
  have h1 := mul_le_mul_of_nonneg_left hμ hc
  have h2 := mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hh)
  linarith only [h1,h2,hprice]

namespace Valid

variable {r : ListRate} {d : ℕ} (h : r.Valid d)

include h in

theorem adjusted_cross {n μ u δ : ℝ}
    (hu : u ≤ 65534+d) (hn : n ≤ 262144) (hμ : 0 ≤ μ) (hle : μ ≤ 1)
    (hδ : 0 ≤ δ) (hfloor : u-2 ≤ n*μ)
    (hbulk : d ≤ 13500 → μ ≤ 1/3 → n*(1-μ) ≤ 178344+4*δ) :
    u-2 ≤ (r.cross:ℝ)*(μ+δ/120000) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩ := h.good
  rcases hcr with hfull | ⟨hsmall,hcross⟩
  · rw [hfull,Nat.cast_ofNat]
    linarith only [hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
  have hc : (r.cross:ℝ) = 178344+(65532+r.hi:ℝ) := by exact_mod_cast hcross
  have hl : (243438:ℝ) ≤ r.cross := by
    linarith only [hc,Nat.cast_nonneg (α:=ℝ) r.hi]
  have ha : u-2 ≤ 65532+(r.hi:ℝ) := by
    have hd : (d:ℝ) ≤ r.hi := by exact_mod_cast h.right
    linarith only [hu,hd]
  have hx := mul_le_mul_of_nonneg_right hl hδ
  rcases le_or_gt μ (1/3) with hm|hm
  · have hb := hbulk (h.right.trans hsmall) hm
    have h₁ := mul_le_mul_of_nonneg_right hfloor (sub_nonneg.mpr hle)
    have h₂ := mul_le_mul_of_nonneg_right hb hμ
    have h₃ := mul_le_mul_of_nonneg_right ha hμ
    have h₄ := mul_le_mul_of_nonneg_right hm hδ
    have h₅ := congrArg (fun v : ℝ => v*μ) hc
    linarith only [h₁,h₂,h₃,h₄,h₅,hx,hδ]
  · have hh : (r.hi:ℝ) ≤ 13500 := by exact_mod_cast hsmall
    linarith only [ha,hh,hm,hx,hδ,mul_le_mul_of_nonneg_right hl hμ]

include h in
theorem miss {μ h' : ℝ}
    (hmax : h' ≤ 65534 + d) (hbound : h'-2 ≤ r.cross*μ) :
    (r.alpha : ℝ) + h' - 65532 ≤ r.c*μ := by
  obtain ⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩ := h.good
  have hm : (0 : ℝ) < r.cross := by exact_mod_cast (show 0 < r.cross by omega)
  have hm' : (65532 : ℝ)+r.hi ≤ r.cross := by exact_mod_cast hh
  have hh' : h'-2 ≤ (65532 : ℝ)+r.hi := by
    have h' : (d : ℝ) ≤ r.hi := by exact_mod_cast h.right
    linarith only [h',hmax]
  have hp' : ((r.alpha : ℝ)+r.hi+2)*r.cross ≤ (r.c : ℝ)*(65532+r.hi) := by
    exact_mod_cast hp
  have hfinal := interpolate_price (u := (r.alpha : ℝ)) (t := 65530) (c := (r.c : ℝ))
    hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only [hp'])
  linarith only [hfinal]

include h in
theorem impossible {μ u s : ℝ}
    (hs : s ≤ r.alpha) (hu : u ≤ 65534+d) (hcross : u-2 ≤ (r.cross:ℝ)*μ)
    (hminor : (r.c : ℝ)*(s-18266+(r.beta-s)*μ) ≤
      s*s - (d:ℝ)*d + 2*s + (r.beta-s)*(s+u-65533)) : False := by
  obtain ⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩ := h.bounds
  have hA : (r.alpha:ℝ) ≤ r.beta := by exact_mod_cast hb.le
  have he' : (r.alpha:ℝ)+r.beta+2 = r.c := by exact_mod_cast he
  have hdet := h.determinant (le_refl _) hb.le
  have hl : (r.alpha:ℝ)*r.alpha + 2*r.alpha+10 ≤
      (r.c:ℝ)*((r.alpha-18266:ℕ):ℝ) + (d:ℝ)*d := by exact_mod_cast hdet
  rw [Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
  have h1 := mul_le_mul_of_nonneg_left (h.miss hu hcross)
    (sub_nonneg.mpr (hs.trans hA))
  have h2 := congrArg (fun x : ℝ => x*(s-r.alpha)) he'
  linarith only [hminor,hl,h1,h2,hs,hA]

end Valid
end Aster71.ListRate
end
end

noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

structure ListDistribution (f : ListFamily) where
  support : Finset K
  inside : support ⊆ f.labels
  weight : K → ℝ
  pos : ∀ z ∈ support, 0 ≤ weight z
  total : ∑ z ∈ support, weight z = 1
  atom : ∀ z ∈ support, 262144 * weight z ≤ 5

namespace ListDistribution

variable {f : ListFamily} (p : ListDistribution f) {s : Finset I}

def hit (i : I) := ∑ z ∈ p.support, if i ∈ f.hits z then p.weight z else 0

theorem hit_nonneg (i : I) : 0 ≤ p.hit i := by
  apply sum_nonneg
  intro z hz
  exact ite_nonneg (p.pos z hz) le_rfl

theorem hit_le (i : I) : p.hit i ≤ 1 := by
  rw [← p.total]
  apply sum_le_sum
  intro z hz
  split_ifs
  · exact le_rfl
  · exact p.pos z hz

theorem sum_hit (s : Finset I) :
    ∑ i ∈ s, p.hit i =
      ∑ z ∈ p.support, p.weight z * ((s ∩ f.hits z).card : ℝ) := by
  unfold hit
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← sum_filter, show s.filter (fun i => i ∈ f.hits z) = s ∩ f.hits z by
    ext i; simp, sum_const, nsmul_eq_mul, mul_comm]

theorem except (v : K → ℕ) (a : ℕ) (z : K)
    (hd : v z ≤ 262144)
    (hs : ∀ y ∈ p.support, y ≠ z → v y ≤ a) :
    ∑ y ∈ p.support, p.weight y * (v y : ℝ) ≤ a + 5 := by
  calc
    _ ≤ ∑ y ∈ p.support, (p.weight y * (a:ℝ) + if y = z then 5 else 0) := by
      apply sum_le_sum
      intro y hy
      by_cases he : y = z
      · subst y
        rw [ite_eq_left rfl]
        have hd' : (v z : ℝ) ≤ 262144 := by exact_mod_cast hd
        have hz := mul_le_mul_of_nonneg_left hd' (p.pos z hy)
        have hn := mul_nonneg (p.pos z hy) (Nat.cast_nonneg (α := ℝ) a)
        linarith only [p.atom z hy, hz, hn]
      · rw [ite_eq_right he, add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, p.total, one_mul, sum_ite_eq']
      split_ifs <;> linarith

theorem hit_cap (b : f.Basis) (hd : b.d ≤ 13500) {i : I}
    (hmin : ∀ j ∈ s, p.hit i ≤ p.hit j) (hi : 1-p.hit i ≤ 1/3)
    (z : K) (hz : z ∈ p.support) :
    (s ∩ f.hits z).card ≤ 178344 + 4*b.saving z := by
  have hs : ∑ j ∈ s ∩ f.hits z, p.hit j ≤ 131081 := by
    rw [p.sum_hit]
    have hh := p.except (fun y => ((s ∩ f.hits z) ∩ f.hits y).card) 131076 z
      (by rw [← IRSProfile.card_index]; exact card_le_univ _) (by
        intro y hy hne
        have hd := f.pair_hits (p.inside hz) (p.inside hy) hne.symm
        rw [inter_assoc]
        exact (card_le_card (inter_subset_right (s₁ := s))).trans (hd.trans (by decide)))
    exact hh.trans_eq (by norm_num)
  have hf : ∀ j ∈ s ∩ f.hits z, (2:ℝ)/3 ≤ p.hit j := by
    intro j hj
    exact le_trans (by linarith only [hi]) (hmin j (mem_inter.mp hj).1)
  have hconst := (sum_le_sum hf).trans hs
  rw [sum_const,nsmul_eq_mul] at hconst
  have hu : (s ∩ f.hits z).card ≤ 196630 := by
    exact_mod_cast (show ((s ∩ f.hits z).card:ℝ) ≤ 196630 by linarith only [hconst])
  have ht : (s ∩ f.hits z).card ≤ (f.hits z).card := card_le_card inter_subset_right
  unfold ListFamily.Basis.saving
  omega

def credit (b : f.Basis) := ∑ z ∈ p.support, p.weight z * (b.saving z:ℝ)

theorem bulk (b : f.Basis) (hd : b.d ≤ 13500) {i : I}
    (hmin : ∀ j ∈ s, p.hit i ≤ p.hit j) (hi : 1-p.hit i ≤ 1/3) :
    (s.card:ℝ)*(1-(1-p.hit i)) ≤ 178344+4*p.credit b := by
  rw [sub_sub_cancel]
  have h := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul,p.sum_hit] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ z ∈ p.support, (p.weight z * 178344 + 4*(p.weight z * (b.saving z:ℝ))) := by
      apply sum_le_sum
      intro z hz
      have hc : ((s ∩ f.hits z).card:ℝ) ≤ 178344 + 4*(b.saving z:ℝ) := by
        exact_mod_cast p.hit_cap b hd hmin hi z hz
      exact (mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, p.total, one_mul]; rfl

theorem except_restricted (v : K → ℕ) (a : ℕ) (z : K)
    (hd : v z ≤ a + 83800)
    (hs : ∀ y ∈ p.support, y ≠ z → v y ≤ a) :
    ∑ y ∈ p.support, p.weight y * (v y : ℝ) ≤ a + 2 := by
  calc
    _ ≤ ∑ y ∈ p.support, (p.weight y * (a:ℝ) + if y = z then 2 else 0) := by
      apply sum_le_sum
      intro y hy
      by_cases he : y = z
      · subst y
        rw [ite_eq_left rfl]
        have hd' : (v z : ℝ) ≤ (a:ℝ) + 83800 := by exact_mod_cast hd
        have hz := mul_le_mul_of_nonneg_left hd' (p.pos z hy)
        linarith only [p.atom z hy, hz]
      · rw [ite_eq_right he, add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, p.total, one_mul, sum_ite_eq']
      split_ifs <;> linarith

theorem reduced (b : Duo P1.node f.r s 131076) (hsz : s.card ≤ b.a + 83800) :
    ∑ i ∈ s, p.hit i ≤ (b.a : ℝ)+2 := by
  let v (y : K) := (s ∩ f.hits y).card
  rw [p.sum_hit]
  have singled : ∃ z : K, ∀ y, y ∈ p.support → y ≠ z → b.P ≠ f.g y*b.Q := by
    by_cases he : ∃ z ∈ p.support, b.P = f.g z*b.Q
    · obtain ⟨z,hz,hp⟩ := he
      refine ⟨z,fun y hy hne H => ?_⟩
      have hq : b.Q ≠ 0 := by
        intro h
        apply b.det_ne
        simp [hp,h]
      exact f.distinct (p.inside hy) (p.inside hz) hne
        (mul_right_cancel₀ hq (H.symm.trans hp))
    · exact ⟨0,fun y hy _ hp => he ⟨y,hy,hp⟩⟩
  obtain ⟨z,hz⟩ := singled
  apply p.except_restricted v b.a z
  · exact (card_le_card (inter_subset_left (s₁ := s) (s₂ := f.hits z))).trans hsz
  intro y hy hne
  have ht : v y ≤ (b.P-f.g y*b.Q).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (hz y hy hne)) P1.node.injective.injOn
    intro i hi
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    rw [eval_sub, eval_mul, f.mem_hits.mp hj, b.left i hi, sub_self]
  apply ht.trans
  apply (natDegree_sub_le ..).trans
  refine max_le b.fitL.num ?_
  rcases b.fitL.den with hq|hq
  · simp [hq]
  apply natDegree_mul_le.trans
  have := f.degree (p.inside hy)
  omega

theorem find_site (b : Duo P1.node f.r s 131076) (hs : s.Nonempty)
    (hsz : s.card ≤ b.a + 83800) :
    ∃ i ∈ s, 0 ≤ 1-p.hit i ∧
      (s.card:ℝ)-b.a-2 ≤ s.card*(1-p.hit i) ∧ (∀ j ∈ s, p.hit i ≤ p.hit j) := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image s p.hit hs
  refine ⟨i,hi,sub_nonneg.mpr (p.hit_le i),?_,hmin⟩
  · have hx := (sum_le_sum hmin).trans (p.reduced b hsz)
    rw [sum_const,nsmul_eq_mul] at hx
    linarith only [hx]

theorem sum_base (i : I) (x y : ℝ) :
    ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then x else y) =
      x+(y-x)*(1-p.hit i) := by
  calc
    _ = ∑ z ∈ p.support, (p.weight z * y + (x-y)*
        (if i ∈ f.hits z then p.weight z else 0)) := by
      apply sum_congr rfl
      intro z _
      split_ifs <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, p.total]
      unfold hit
      ring

theorem minor_false (b : f.Basis) {r : ListRate} (hr : r.Valid b.d)
    (g : Duo P1.node f.r s 131076) (hs : s.Nonempty) {x₀ A : ℕ}
    (hx₁ : b.d ≤ x₀) (hx₂ : x₀ ≤ r.alpha)
    (ha : A + g.a + 65534 ≤ x₀ + s.card)
    (hm : ∀ i ∈ s, (r.c : ℝ) *
        ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
          else ((r.beta-b.heightDiscount z:ℕ):ℝ)) ≤
       ((x₀*x₀ - b.d*b.d + 2*x₀ + (r.beta-x₀)*(A+1) : ℕ) : ℝ)) : False := by
  have bound := b.restrict_bound P1.node.injective g (subset_univ _)
  have hsize : s.card ≤ 65534+b.d+g.a := by
    have := b.leftSize
    have := b.rightSize
    have := g.sum
    omega
  have hsz : s.card ≤ g.a + 83800 := by have := b.range; omega
  obtain ⟨i,hi,hμ,hfloor,hmin⟩ := p.find_site g hs hsz
  have hu : (s.card : ℝ)-g.a ≤ 65534 + b.d := by
    rw [sub_le_iff_le_add]
    exact_mod_cast hsize
  have hn : (s.card : ℝ) ≤ 262144 := by
    exact_mod_cast (show s.card ≤ 262144 by rw [← IRSProfile.card_index]; exact card_le_univ _)
  have hδ : 0 ≤ p.credit b :=
    sum_nonneg (fun z hz => mul_nonneg (p.pos z hz) (Nat.cast_nonneg _))
  have hcross := hr.adjusted_cross hu hn hμ
    (by linarith only [p.hit_nonneg i]) hδ hfloor (fun hd => p.bulk b hd hmin)
  apply hr.impossible (s := (x₀:ℝ)) (by exact_mod_cast hx₂) hu hcross
  obtain ⟨_,_,_,_,hwidth,_,_,hα,hβ,_,_,he⟩ := hr.bounds
  have hbx : x₀ ≤ r.beta := hx₂.trans hβ.le
  have hbx' : (x₀:ℝ) ≤ r.beta := by exact_mod_cast hbx
  have hA : (A:ℝ)+g.a+65534 ≤ x₀+(s.card:ℝ) := by exact_mod_cast ha
  have hA' := mul_le_mul_of_nonneg_left
    (show (A:ℝ)+1 ≤ x₀+((s.card : ℝ)-g.a)-65533 by linarith only [hA])
    (sub_nonneg.mpr hbx')
  have hc := hm i hi
  have hupper : (r.beta:ℝ) ≤ 120000 := by
    exact_mod_cast (show r.beta ≤ 120000 by omega)
  have hgap : (r.beta:ℝ)-x₀ ≤ 120000 := by
    linarith only [hupper,Nat.cast_nonneg (α:=ℝ) x₀]
  have hgain : (x₀:ℝ)-18266+(r.beta-x₀)*(1-p.hit i+p.credit b/120000) ≤
      ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
          else ((r.beta-b.heightDiscount z:ℕ):ℝ)) := by
    calc
      _ ≤ (x₀:ℝ)-18266+(r.beta-x₀)*(1-p.hit i)+p.credit b := by
        linarith only [mul_le_mul_of_nonneg_right hgap hδ]
      _ = (∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then (x₀:ℝ)-18266
          else (r.beta:ℝ)-18266))+p.credit b := by rw [p.sum_base]; ring
      _ ≤ _ := by
        unfold credit
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro z hz
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
        have hbase (w : ℕ) : (w:ℝ)-18266+b.saving z ≤ ((w-b.heightDiscount z:ℕ):ℝ) := by
          have h : w + b.saving z ≤ w-b.heightDiscount z+18266 := by
            unfold ListFamily.Basis.heightDiscount
            have hh : b.saving z ≤ 18266 := (min_le_left ..).trans (Nat.sub_le ..)
            omega
          have h' := (Nat.cast_le (α:=ℝ)).mpr h
          rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at h'
          linarith only [h']
        split_ifs <;> exact hbase _
  have hw := (mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) r.c)).trans hc
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hw
  push_cast at hw
  rw [Nat.cast_sub hbx] at hw
  linarith only [hw, hA']

end ListDistribution
end Aster71
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : ListFamily} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

namespace ListGeneric
variable (h : ListGeneric b ι u φ ρ D P Q V W v n)

include h in
theorem proper_mix (p : Primitive V W b.d x t) (ht : 0 < t) :
    (b.shift ι u).mixQ ρ p.A p.B ≠ 0 := by
  let d := b.shift ι u
  exact p.mix_nonzero d ρ v h.fresh ht h.left h.right

end ListGeneric
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : ListFamily} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

theorem size_bound_list {k : ℕ} (hk : k=262144) (hx : x ≤ 65534) :
    196610+x < k+131076 := by omega

theorem price_bound_list {s : Finset I} {a t : ℕ} (h : t+a+sᶜ.card=196610+x) :
    t+a+65534 ≤ x+s.card := by
  have hs := card_add_card_compl s
  rw [IRSProfile.card_index] at hs
  omega

namespace ListGeneric
variable (h : ListGeneric b ι u φ ρ D P Q V W v n)

include h in
theorem residual (p : Primitive V W b.d x t) (ht : 0 < t) (hx : x ≤ 65534) :
    ∃ (s : Finset I) (g : Duo P1.node f.r s 131076) (A : ℕ),
      s.Nonempty ∧ A+g.a+65534 ≤ x+s.card ∧
      Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A) := by
  let d := b.shift ι u
  have hq := h.proper_mix p ht
  have ha : d.a + p.A.natDegree ≤ 196610+x := by
    change b.a + p.A.natDegree ≤ _
    have := b.leftSize
    have := p.capA
    omega
  have hb : d.b + p.B.natDegree ≤ 196610+x := by
    change b.b + p.B.natDegree ≤ _
    have := b.rightSize
    have := p.capB
    omega
  have hn := size_bound_list (k:=Fintype.card I) IRSProfile.card_index hx
  obtain ⟨s,g,A,hs,hA,hG⟩ := d.retain (n:=196610+x) ha hb hq hn
  exact ⟨s,g,A,hs,price_bound_list hA,hG⟩

end ListGeneric
end Aster71
end
end
end UnitBevelLoss

section UnitBevelMarch
-- ListGraph03
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 55000

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : ListFamily} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F} {r : ListRate}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

structure ListCurve (b : f.Basis) (ι : K →+* E) (u : E)
    (φ : MvPolynomial σ E →+* F) (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E))
    (n : ℕ) (r : ListRate) where
  valid : r.Valid b.d
  enough : 2*r.beta ≤ n
  p : ListDistribution f
  j : K → σ → E
  samples : ∀ z ∈ p.support, b.Sample ι u D P Q n z (j z)
  cut : ∀ (R : MvPolynomial σ E) (height : ℕ) (order : K → ℕ),
    φ R ≠ 0 → Cost D P Q n height R → (∀ z ∈ p.support, order z ≤ 262144) →
    (∀ z ∈ p.support, Near φ (j z) (order z) R) →
    (r.c:ℝ)*(∑ z ∈ p.support, p.weight z*(order z:ℝ)) ≤ (height:ℝ)

namespace ListCurve

variable (C : ListCurve b ι u φ D P Q n r)
  (h : ListGeneric b ι u φ ρ D P Q V W v n)

include C in
theorem singular (h₁ : r.alpha ≤ y) (h₂ : y ≤ r.beta) :
    φ (square P Q (y+b.d) (y-b.d)).det = 0 := by
  by_contra hne
  obtain ⟨hd,_,_,_,_,_,_,ha,_,hbeta,_,_⟩ := C.valid.bounds
  have hy : 18266 ≤ y := ha.le.trans h₁
  have hn : 2*y ≤ n := (Nat.mul_le_mul_left _ h₂).trans C.enough
  generalize hδ : (18266:ℕ) = δ at hd hy
  have hs (z : K) (hz : z ∈ C.p.support) :=
    ListFamily.Basis.Sample.square (C.samples z hz) (C.p.inside hz) hδ hy hn
  have hk := C.cut _ _ (fun _ => y-δ) hne (square_cost (hd.trans hy) hn)
    (fun _ _ => by omega) (fun z hz => Ideal.mem_sup_right (hs z hz))
  rw [←hδ,←sum_mul,C.p.total,one_mul] at hk
  have hx : r.c*(y-18266) ≤ y*y-b.d*b.d+2*y := by exact_mod_cast hk
  have hdy := Nat.mul_le_mul (hd.trans hy) (hd.trans hy)
  have he := C.valid.determinant h₁ h₂
  omega

include C h in
theorem primitive : ∃ x, b.d ≤ x ∧ x < r.alpha ∧
    Nonempty (Primitive V W b.d x (r.beta+x)) := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,_,_,_⟩ := C.valid.bounds
  refine jet_of_square_run (hd.trans_lt ha) hb.le h.liveL h.liveR ?_
  intro y h₁ h₂
  have hn : 2*y ≤ n := (Nat.mul_le_mul_left _ h₂).trans C.enough
  exact (h.presents.square_zero (by omega : y+b.d+(y-b.d) ≤ n)).mp (C.singular h₁ h₂)

include C h in
theorem impossible : False := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,hbeta,halpha,_⟩ := C.valid.bounds
  obtain ⟨x,hx,hx',p⟩ := C.primitive h
  let p' := Classical.choice p
  obtain ⟨s,g,T,hs,hT,H⟩ := h.residual p' (by omega) (by omega)
  let e : (Fin (x+r.beta) ⊕ Fin (r.beta-x)) ≃ Col (r.beta+b.d) (r.beta-b.d) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hm : x+r.beta ≤ n := (show x+r.beta ≤ 2*r.beta by omega).trans C.enough
  let c := Classical.choice (p'.common h.coeff h.presents h.liveL
    (by omega) (by omega) (by omega) (by omega) hm (by omega) e)
  apply C.p.minor_false b C.valid g hs hx hx'.le hT
  intro i hi
  obtain ⟨R,hne,hw,ho⟩ := ListFamily.Basis.rectangular_witness (Classical.choice H)
    h.fresh hx (hx'.trans hb) (ha.trans hb).le C.enough e c hi
  have hc := C.cut R _ (fun z => if i ∈ f.hits z then x-b.heightDiscount z else r.beta-b.heightDiscount z) hne hw
    (fun z _ => by split_ifs <;> omega) (fun z hz => ho z (C.p.inside hz) _ (C.samples z hz))
  simpa only [Nat.cast_ite] using hc

end ListCurve
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ τ : Type} [Field E] [Field F] [Finite τ]
  {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t l h c : ℕ}
  {T : Finset K} {S : Ideal (MvPolynomial τ E)} {r : ListRate} {j : K → τ → E}

namespace ListGeneric
variable (H : ListGeneric b ι u φ ρ D P Q V W v n)

include H in
theorem moving_polynomial (hn : 0 < n) :
    ∃ G, Cost D P Q n 1 G ∧ ∀ c, φ G ≠ ρ c := by
  have hL := H.presents.left 0 hn
  have hR := H.presents.right 0 hn
  rw [pow_zero,one_mul] at hL hR
  let d := b.shift ι u
  by_cases hq : eval 0 d.Q ≠ 0
  · refine ⟨P.coeff 0,fun w c _ hB => ?_,?_⟩
    · simpa only [zero_mul,zero_add,one_mul] using hB.left 0 hn
    rw [hL]
    exact moving_base H.moving hq H.left
  have hs : eval 0 d.S ≠ 0 := by
    intro hs
    apply d.unit_at_zero H.fresh
    rw [not_not.mp hq,hs,mul_zero,zero_mul,sub_zero]
  refine ⟨Q.coeff 0,fun w c _ hB => ?_,?_⟩
  · simpa only [zero_mul,zero_add,one_mul] using hB.right 0 hn
  rw [hR]
  exact moving_base H.moving hs H.right

include H in
theorem separator (hn : 0 < n) (x : σ → E) :
    ∃ G, φ G ≠ 0 ∧ Cost D P Q n 1 G ∧ Near φ x 1 G := by
  obtain ⟨G,hG,hc⟩ := H.moving_polynomial hn
  refine ⟨G-MvPolynomial.C (MvPolynomial.eval x G),?_,fun w c hD hB => ?_,?_⟩
  · rw [map_sub,H.coeff,sub_ne_zero]
    exact hc _
  · exact (hG w c hD hB).sub ((WeightCap.const _).mono (Nat.zero_le _))
  apply Ideal.mem_sup_right
  rw [thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]

end ListGeneric

namespace Chart
variable (C : Chart φ S D P Q n l)
  (hl : CurveLevel S T j l r.c 262144 t)
  (H : ListGeneric b ι u φ ρ D P Q V W v n)

include C H hl in
theorem atom_list (hr : r.Valid b.d) (hn : 0 < n) {z : K} (hz : z ∈ T) :
    262144 * CurveLevel.weight S T j t z ≤ 5 := by
  let ord := fun y : K => if z=y then 1 else (0:ℕ)
  obtain ⟨G,hG,hc,he⟩ := H.separator hn (C.point (j z))
  have hh := C.counted hl (ord:=ord) hG hc
    (fun _ _ => by unfold ord;split_ifs <;> decide) (by
      intro y hy
      unfold ord
      split_ifs with h
      · subst y
        exact he
      apply Ideal.mem_sup_right
      exact in_thick.mpr fun _ h' => (Nat.not_lt_zero _ h').elim)
  have hh' : (r.c:ℝ)*CurveLevel.weight S T j t z ≤ 1 := by
    simpa [ord,mul_ite,hz] using hh
  have hc : (95000:ℝ) ≤ r.c := by exact_mod_cast hr.bounds.2.2.2.1
  have hp : 0 ≤ CurveLevel.weight S T j t z := by unfold CurveLevel.weight;positivity
  linarith only [hh',mul_le_mul_of_nonneg_right hc hp,hp]

include C H in
theorem curve_list (hr : r.Valid b.d) (hn : 2*r.beta ≤ n)
    (ht : T ⊆ f.labels) (hu : Set.InjOn j (T : Set K)) (hs : S.IsPrime) (hd : dim S = 1)
    (hj : ∀ z ∈ T, b.Sample ι u D P Q n z (C.point (j z))) :
    Cap (volume S (T.image j)) 1 (curveRate S l r.c) := by
  by_contra heavy
  obtain ⟨m,hm⟩ := not_linear_bound heavy (262144*l)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm
  have h₀ : CurveLevel S T j l r.c 262144 m := ⟨hs,hd,hu,C.scale,hm⟩
  have hp : 0 < n := by
    obtain ⟨_,_,_,_,_,_,_,ha,hb,_⟩ := hr.bounds
    omega
  let p : ListDistribution f := ⟨T,ht,CurveLevel.weight S T j m,
    fun z _ => by unfold CurveLevel.weight;positivity, h₀.total,
    fun z hz => C.atom_list h₀ H hr hp hz⟩
  let curve : ListCurve b ι u φ D P Q n r :=
    ⟨hr,hn,p,fun z => C.point (j z),hj,fun R h order hne hc ho hv =>
      C.counted h₀ hne hc ho hv⟩
  exact curve.impossible H

end Chart
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ τ : Type} [Field E] [Field F] [Finite τ]
  {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n c l : ℕ} {w : σ → ℕ}

namespace ListFamily.Basis

theorem source_generic (b : f.Basis) (ι : K →+* E) (u : E)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    (hD : φ D ≠ 0) (hm : ∀ c, φ (G 0) ≠ ρ c) (hn : 0 < n) :
    ListGeneric b ι u φ ρ D (b.sourceL ι u D G n) (b.sourceR ι u D G n)
      ((translate ι u b.P).map ρ - (translate ι u b.Q).map ρ * unwind φ D G n)
      ((translate ι u b.R).map ρ - (translate ι u b.S).map ρ * unwind φ D G n)
      (φ (G 0)) n := by
  refine ⟨hφ,hf,hm,⟨hD,defect_eval hφ (unwind_coeff hD G) _ _,
    defect_eval hφ (unwind_coeff hD G) _ _⟩,?_,?_⟩
  · rw [eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
    rfl
  rw [eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
  rfl

end ListFamily.Basis
end Aster71
end
end

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ τ : Type} [Field E] [Field F]
  {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {n c l : ℕ} {w : σ → ℕ}

namespace Embedding

variable (B : Embedding E σ τ)

variable [Finite τ] {r : ListRate} {T : Finset K} {j : K → σ → E}

theorem curve_list (hr : r.Valid b.d) (hn : 2*r.beta ≤ n) (hl : 0 < l)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    (hD : φ D ≠ 0) (hm : ∀ c, φ (G 0) ≠ ρ c)
    (h : B.Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l)
    (hd : dim (B.pull (RingHom.ker φ)) = 1)
    (ht : T ⊆ f.labels) (hj : Set.InjOn j (T : Set K))
    (hu : ∀ z ∈ T, eval (j z) D ≠ 0)
    (hG : ∀ z ∈ T, ∀ i < n, eval (j z) (G i) =
      (eval (j z) D)^i * (translate ι u (f.g z)).coeff i) :
    Cap (volume (B.pull (RingHom.ker φ)) (T.image (B.image ∘ j))) 1
      (curveRate (B.pull (RingHom.ker φ)) l r.c) := by
  have hi : 0 < n := by
    obtain ⟨_,_,_,_,_,_,_,ha,hb,_⟩ := hr.bounds
    omega
  have H := b.source_generic ι u hf hφ hD hm hi
  have hp : (B.pull (RingHom.ker φ)).IsPrime :=
    (RingHom.ker_isPrime φ).comap B.tile
  have hji : Set.InjOn (B.image ∘ j) (T : Set K) :=
    fun _ hx _ hy he => hj hx hy (B.image_inj he)
  refine (B.chart φ hl h).curve_list H hr hn ht hji hp hd (fun z hz => ?_)
  rw [Function.comp_apply,B.chart_point]
  exact b.source_sample ι u z (hu z hz) (hG z hz)

end Embedding
end Aster71
end
end

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical

variable {E σ : Type} [Field E] [Fintype σ] {n a b c l : ℕ}

namespace Box
variable (p : Box σ)

theorem realizes_list {f : ListFamily} (B : f.Basis) (ι : Koala73.Protocol.K →+* E)
    (u : E) {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
    (ha : l*a ≤ p.a) (hb : l*b ≤ p.b)
    (h₁ : WeightCap p.S a D) (h₂ : WeightCap p.T b D)
    (h₃ : ∀ i < n, WeightCap p.S (i*a+a) (G i))
    (h₄ : ∀ i < n, WeightCap p.T (i*b+b) (G i)) :
    (p.chart E).Realizes D (B.sourceL ι u D G n) (B.sourceR ι u D G n) n l := by
  intro R h hR
  exact p.power (hR _ _ h₁ (B.source_budget ι u h₁ h₃))
    (hR _ _ h₂ (B.source_budget ι u h₂ h₄)) ha hb

end Box
end Aster71
end
end

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] [Fintype σ]
  {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n a c l : ℕ} {r : ListRate}
  {T : Finset K} {j : K → σ → E} {B : Box σ}

structure ListOnCurve (f : ListFamily) (ι : K →+* E) (u : E) (j : K → σ → E)
    (T : Finset K) (B : Box σ) (l n : ℕ)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) : Prop where
  scale : 0 < l
  fresh : ∀ i, nodeAt ι u i ≠ 0
  inside : T ⊆ f.labels
  inj : Set.InjOn j (T : Set K)
  unit : ∀ z ∈ T, eval (j z) D ≠ 0
  motion : ∀ z ∈ T, ∀ i < n, eval (j z) (G i) =
      (eval (j z) D)^i * (translate ι u (f.g z)).coeff i
  first : ∃ a, l*a ≤ B.a ∧ WeightCap B.S a D ∧
    ∀ i < n, WeightCap B.S (i*a+a) (G i)
  second : ∃ c, l*c ≤ B.b ∧ WeightCap B.T c D ∧
    ∀ i < n, WeightCap B.T (i*c+c) (G i)

attribute [-instance] Fintype.decidablePiFintype in
theorem ListOnCurve.cap (h : ListOnCurve f ι u j T B l n D G)
    (hr : r.Valid b.d) (hn : 2*r.beta ≤ n)
    (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    (hD : φ D ≠ 0) (hm : ∀ c, φ (G 0) ≠ ρ c)
    (hd : dim (RingHom.ker φ) = 1) :
    Cap (volume (RingHom.ker φ) (T.image j)) 1
      (((r.c:ℚ)*leading B (RingHom.ker φ))/l) := by
  obtain ⟨a,ha,h₁,h₃⟩ := h.first
  obtain ⟨c,hc,h₂,h₄⟩ := h.second
  have H : (B.chart E).Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l :=
    B.realizes_list b ι u ha hc h₁ h₂ h₃ h₄
  have he := (B.chart E).curve_list hr hn h.scale h.fresh hφ hD hm H
    (((B.chart E).dimension _).trans hd) h.inside h.inj h.unit h.motion
  rw [←Finset.image_image,(B.chart E).volume_eq] at he
  exact he

end Aster71
end
end

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E σ : Type} [Field E] [Fintype σ] {d : Derivation ℤ E E}
  {w : σ → ℕ} {n c : ℕ} {P : MvPolynomial σ E}

namespace Motion
variable (m : Motion E σ)

variable {f : ListFamily} {ι : K →+* E} {u : E} {j : K → σ → E}
  {T : Finset K} {B : Box σ} {a l : ℕ}

theorem sample_stream_list (h : ∀ z ∈ T, m.Regular d (j z))
    (h₀ : ∀ z ∈ T, j z m.value = (translate ι u (f.g z)).coeff 0)
    (hd : ∀ c, d (ι c) = 0) (hu : d u = 1)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (z : K) (hz : z ∈ T) (i : ℕ) (hi : i < n) :
    eval (j z) (m.flow d i) =
      (eval (j z) m.D)^i * (translate ι u (f.g z)).coeff i :=
  (h z hz).run (fun i => (translate ι u (f.g z)).coeff i)
    (h₀ z hz) (translated_derivative hd hu (f.g z)) hc i hi

theorem onCurve_list (h : ∀ z ∈ T, m.Regular d (j z))
    (h₀ : ∀ z ∈ T, j z m.value = (translate ι u (f.g z)).coeff 0)
    (hd : ∀ c, d (ι c) = 0) (hu : d u = 1)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (ht : T ⊆ f.labels)
    (hj : Set.InjOn j (T : Set K)) (hl : 0 < l)
    (h₁ : m.Small B.S a) (h₂ : m.Small B.T c)
    (ha : l*a ≤ B.a) (hb : l*c ≤ B.b) :
    ListOnCurve f ι u j T B l n m.D (m.flow d) :=
  ⟨hl,hf,ht,hj,fun z hz => (h z hz).unit,m.sample_stream_list h h₀ hd hu hc,
    ⟨a,ha,h₁.denom,fun i _ => h₁.flow d i⟩,
    ⟨c,hb,h₂.denom,fun i _ => h₂.flow d i⟩⟩

end Motion
end Aster71
end
end

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Fintype σ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ}

open Koala73.Protocol

variable {f : ListFamily} {basis : f.Basis} {ι : K →+* E} {X₀ : E}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E} {n : ℕ} {r : ListRate}
  {U S : Finset K} {j : K → σ → E} {B : Box σ}

omit [Fintype σ] in
theorem ListOnCurve.sub (h : ListOnCurve f ι X₀ j U B l n D G) (hs : S ⊆ U) :
    ListOnCurve f ι X₀ j S B l n D G :=
  ⟨h.scale,h.fresh,Subset.trans hs h.inside,h.inj.mono hs,
    fun z hz => h.unit z (hs hz),fun z hz => h.motion z (hs hz),h.first,h.second⟩

attribute [-instance] Fintype.decidablePiFintype in
theorem ListOnCurve.onPrime (h : ListOnCurve f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K))
    (hp : P.IsPrime) (hd : dim P = 1) (hs : ∀ z ∈ U, j z ∈ zeroLocus E P) :
    Cap (load P U j (fun _ => 1)) 1 (((r.c:ℚ)/l)*coeff (B.chart E) P 1) := by
  by_cases hu : U.card ≤ 1
  · refine load_unit hd ?_
    rw [le_div_iff₀ (Nat.cast_pos.mpr h.scale)]
    exact_mod_cast (Nat.mul_le_mul_right l hu).trans (by simpa using hl)
  obtain ⟨z,hz,z',hz',hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hu)
  obtain ⟨F,inst,φ,rfl⟩ := prime_map hp
  let ρ : E →+* F := φ.comp MvPolynomial.C
  have he {p : MvPolynomial σ E} (a : K) (ha : a ∈ U) (h₀ : φ p = 0) :
      eval (j a) p = 0 := by
    rw [←aeval_eq_eval]
    exact hs a ha p h₀
  have hD : φ D ≠ 0 := fun h₀ => h.unit z hz (he z hz h₀)
  have hm (c : E) : φ (G 0) ≠ ρ c := by
    intro h₀
    have h₁ : φ (G 0 - MvPolynomial.C c) = 0 := by rw [map_sub];exact sub_eq_zero.mpr h₀
    have h₂ (a : K) (ha : a ∈ U) : eval (j a) (G 0) = c := by
      have h₃ := he a ha h₁
      rwa [eval_sub,eval_C,sub_eq_zero] at h₃
    exact hne (hv hz hz' ((h₂ z hz).trans (h₂ z' hz').symm))
  have hh := h.cap hr hn (ρ:=ρ) (fun _ => rfl) hD hm hd
  have hq : leading B (RingHom.ker φ) = coeff (B.chart E) (RingHom.ker φ) 1 := by
    rw [leading,Polynomial.leadingCoeff,coeff]
    exact congrArg _ (((B.chart E).dimension _).trans hd)
  rw [load_one h.inj,div_mul_eq_mul_div,←hq]
  exact hh

theorem ListOnCurve.all (h : ListOnCurve f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K)) :
    RateCap (B.chart E) I U j (fun _ => 1) 1 ((r.c:ℚ)/l) := by
  intro P _ hp hd
  rw [←load_incident]
  exact (h.sub incident_sub).onPrime hr hn hl (hv.mono incident_sub) hp hd
    (fun _ hz => (mem_incident.mp hz).2)

end Aster71
end
end

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : ListFamily} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : ListRate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

structure ListJetData (f : ListFamily) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (T : Finset K) (i : Coord) (n : ℕ) : Prop where
  constant : ∀ c, d (ι c) = 0
  unit : d u = 1
  char : ∀ m, m+1 < n → (m+1:E) ≠ 0
  fresh : ∀ a, nodeAt ι u a ≠ 0
  inside : T ⊆ f.labels
  values : Set.InjOn (fun z => j z 0) (T : Set K)
  init : ∀ z ∈ T, j z 0 = (translate ι u (f.g z)).coeff 0
  aligned : ∀ z ∈ T, Aligned d (j z) i

theorem ListJetData.inj (h : ListJetData f ι u d j T i n) : Set.InjOn j (T : Set K) :=
  fun _ hz _ hy h' => h.values hz hy (congrFun h' 0)

theorem ListJetData.sub {a : Coord} (h : ListJetData f ι u d j T i n)
    (hs : S ⊆ T) (ha : a ≤ i) : ListJetData f ι u d j S a n :=
  ⟨h.constant,h.unit,h.char,h.fresh,Subset.trans hs h.inside,h.values.mono hs,
    fun z hz => h.init z (hs hz),fun z hz => (h.aligned z (hs hz)).sub ha⟩

end Aster71
end
end

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : ListFamily} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : ListRate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {M : Motion E Coord} {c : ℚ}

def Motion.check_list (M : Motion E Coord) (d : Derivation ℤ E E)
    {f : ListFamily} (basis : f.Basis) (ι : K →+* E) (u : E) (n y : ℕ) :=
  (square (basis.sourceL ι u M.D (M.flow d) n) (basis.sourceR ι u M.D (M.flow d) n)
    (y+basis.d) (y-basis.d)).det

theorem Motion.Small.check_list {W : Coord → ℕ} (h : M.Small W s) (d : Derivation ℤ E E)
    (basis : f.Basis) (ι : K →+* E) (u : E) {y : ℕ}
    (hy : basis.d ≤ y) (hn : 2*y ≤ n) :
    WeightCap W ((y*y+2*y-basis.d*basis.d)*s) (M.check_list d basis ι u n y) := by
  have hh := (basis.source_budget (G:=M.flow d) (n:=n) ι u h.denom
    (fun _ _ => h.flow d _)).square hy hn
  have he : y*y + 2*y - basis.d*basis.d = y*y - basis.d*basis.d + 2*y := by
    have := Nat.mul_le_mul hy hy
    omega
  rw [he,add_mul]
  exact hh

theorem ListJetData.check_list (h : ListJetData f ι u d j T i n)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (h₀ : M.value = 0)
    (basis : f.Basis) {y δ : ℕ} (hδ : 18266=δ) (hy : δ ≤ y) (hn : 2*y ≤ n) :
    ∀ z ∈ T, M.check_list d basis ι u n y ∈ thick (j z) (y-δ) := by
  intro z hz
  have hc : ∀ a ∈ T, j a M.value = (translate ι u (f.g a)).coeff 0 :=
    by rw [h₀];exact h.init
  have hh := M.sample_stream_list hm hc h.constant h.unit h.char z hz
  exact (basis.source_sample ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn

theorem Heavy.singular_graph_list (h : Heavy B P T j s v l c r.graph)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n)
    (hJ : ListJetData f ι u d j T i n)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (h₀ : M.value = 0)
    (hs : M.Small B.S s) (hv : M.Small B.T v) :
    Still (M.differential d) P 1600000 (M.check_list d basis ι u n r.x) := by
  obtain ⟨hd,hx,_⟩ := hr.bounds
  have h' : basis.d ≤ r.x := hd.trans (le_trans (by decide) hx)
  have hfee : Tariff B s v (M.check_list d basis ι u n r.x) (r.wt basis.d) :=
    ⟨hs.check_list _ _ _ _ h' hn,hv.check_list _ _ _ _ h' hn⟩
  have ht := hr.charges.2.1
  have hw : 18266 < r.x := by omega
  generalize hδ : (18266:ℕ) = δ at hw ht
  exact h.still hfee (t:=r.x-δ) (by omega)
    (by rw [mul_comm _ r.graph];omega)
    (hJ.check_list hm h₀ basis hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) (Motion.controlled hs hv hm).deriv

end Aster71
end
end
end UnitBevelMarch

section UnitBevelPlans
-- ListGraph04
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a b k x : ℕ} {u : E} {ι : K →+* E}

variable {f : ListFamily} {b : f.Basis}

abbrev ListProjectivePair (φ : MvPolynomial (Fin 4) E →+* F) (b : f.Basis)
    (ι : K →+* E) (u : E) (G : Polynomial F) (x n : ℕ) :=
  Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n

namespace Orbit
variable (h : Orbit φ M d δ)
include h

theorem pair_list (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ baseMap φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.check_list d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : ListProjectivePair φ b ι u (unwind φ M.D (M.flow d) n) y n,
        sweep δ q.A = 0 ∧ sweep δ q.B = 0 := by
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [Motion.flow];exact hm) (by omega : 0<n)
  have hv := (hh.presents.square_zero (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr (hchar i hi)
  have hm₁ := h.horizontal_row hc hu hchar b.P b.Q
  have hm₂ := h.horizontal_row hc hu hchar b.R b.S
  exact continue_n (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.liveL hh.liveR hm₁ hm₂ hx hv

end Orbit
end Aster71
end
end

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : ListFamily} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : ListRate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}

structure ListReconstruction (φ : MvPolynomial Coord E →+* F) (basis : f.Basis)
    (ι : K →+* E) (u : E) (M : Motion E Coord) (d : Derivation ℤ E E)
    (n x : ℕ) where
  deriv : Derivation ℤ F F
  orbit : Orbit φ M d deriv
  moving : ∀ a, φ (MvPolynomial.X M.value) ≠ baseMap φ a
  clear : Fractions φ
  size : ℕ
  lower : basis.d ≤ size
  upper : size < x
  pair_list : ListProjectivePair φ basis ι u (unwind φ M.D (M.flow d) n) size n
  left : sweep deriv pair_list.A = 0
  right : sweep deriv pair_list.B = 0

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : ListRate} {u : E} {ι : K →+* E}

variable {f : ListFamily} {b : f.Basis}

theorem ListRate.Valid.block (h : r.Valid a) (hk : k = 1000000)
    (hd : a ≤ x) (hx : x < r.x) (s : ℕ) :
    tariff a x k (x+a)*s+(2*x+k)*s ≤ k*(51000*s) := by
  rw [←add_mul,←mul_assoc]
  apply Nat.mul_le_mul_right
  obtain ⟨_,_,_,_,hh⟩ := h.charges
  have h1 := Nat.mul_le_mul hd hd
  have h2 := Nat.mul_le_mul hx.le hx.le
  unfold ListRate.wt at hh
  unfold tariff
  rw [←hk] at hh
  have he : k*51000 = 51000000000 := by rw [hk]
  rw [he]
  have h3 := Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
  rw [mul_comm k (x+a)]
  rw [show r.x+a+2 = (r.x+a)+2 from rfl,add_mul] at hh
  omega

namespace ListReconstruction
variable (h : ListReconstruction φ b ι u M d n x)

def A := back (baseMap φ) u h.pair_list.A.leadingCoeff⁻¹ h.pair_list.A
def B := back (baseMap φ) u h.pair_list.A.leadingCoeff⁻¹ h.pair_list.B

include h in
theorem center (hu : d u = 1) : h.deriv (baseMap φ u) = 1 := by
  have he : h.deriv (baseMap φ u) = baseMap φ (d u) := h.orbit.base _
  rw [he,hu,map_one]

include h in
theorem fixed (hu : d u = 1) : coeffDer h.deriv h.A = 0 ∧ coeffDer h.deriv h.B = 0 :=
  let hf := back_scale_fixed (h.center hu) h.left
  ⟨back_fixed (h.center hu) h.left hf,back_fixed (h.center hu) h.right hf⟩

include h in
theorem normalized : h.A.coeff h.pair_list.A.natDegree = 1 :=
  back_unit _ _ h.pair_list.nonzeroA

end ListReconstruction
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : ListRate} {u : E} {ι : K →+* E}

variable {f : ListFamily} {b : f.Basis}

variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}

theorem mix_unit_list (b : f.Basis) (h : IsCoprime A B)
    (hf : ∀ i, χ (P1.node i) ≠ v)
    (hv : eval v (b.mixP χ A B) = z*eval v (b.mixQ χ A B)) :
    eval v (b.mixQ χ A B) ≠ 0 := by
  have hh : eval v (b.P.map χ) * eval v (b.S.map χ) -
      eval v (b.Q.map χ) * eval v (b.R.map χ) ≠ 0 := by
    rw [←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
      ←Polynomial.map_sub,b.det,locator,Polynomial.map_prod,eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by
      rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr (hf i).symm
  intro hq
  rw [hq,mul_zero] at hv
  simp only [Duo.mixP,Duo.mixQ,eval_add,eval_mul] at hv hq
  have ha : eval v A = 0 := by
    apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval v (b.S.map χ) * hv - eval v (b.R.map χ) * hq
  have hb : eval v B = 0 := by
    apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval v (b.P.map χ) * hq - eval v (b.Q.map χ) * hv
  obtain ⟨x,y,he⟩ := h
  have he' := congrArg (eval v) he
  rw [eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,zero_add,eval_one] at he'
  exact zero_ne_one he'

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : ListRate} {u : E} {ι : K →+* E}

variable {f : ListFamily} {b : f.Basis}

variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}

namespace ListReconstruction
variable (h : ListReconstruction φ b ι u M d n x)

def num := b.mixP ((baseMap φ).comp ι) h.A h.B
def den := b.mixQ ((baseMap φ).comp ι) h.A h.B

theorem normalizer : h.pair_list.A.leadingCoeff⁻¹ ≠ 0 :=
  inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair_list.nonzeroA)

theorem coprime : IsCoprime h.A h.B :=
  back_coprime h.pair_list.gcd _ _ h.normalizer

theorem neA : h.A ≠ 0 := back_ne _ _ h.normalizer h.pair_list.nonzeroA

theorem neB : h.B ≠ 0 := back_ne _ _ h.normalizer h.pair_list.nonzeroB

theorem value (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) :
    eval (baseMap φ u) h.num = φ (MvPolynomial.X M.value)*eval (baseMap φ u) h.den := by
  have hh := b.source_generic ι u hf (φ:=φ)
    (ρ:=baseMap φ) (G:=M.flow d) (fun _ => rfl) h.orbit.denom
    (by rw [Motion.flow];exact h.moving) hn
  obtain ⟨G,hG⟩ := h.pair_list.contact
  have hc := congrArg (eval (0:F)) hG
  unfold row at hc
  rw [eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
    hh.left,hh.right] at hc
  change (eval 0 ((translate ι u b.P).map (baseMap φ)) -
    φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (baseMap φ))) * eval 0 h.pair_list.A +
    (eval 0 ((translate ι u b.R).map (baseMap φ)) -
    φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (baseMap φ))) * eval 0 h.pair_list.B = 0 at hc
  simp only [shifted_value] at hc
  simp only [num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,A,B,back_value]
  linear_combination h.pair_list.A.leadingCoeff⁻¹ * hc

theorem unit (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) :
    eval (baseMap φ u) h.den ≠ 0 := by
  apply mix_unit_list _ h.coprime _ (h.value hf hn)
  intro i he
  apply hf i
  exact sub_eq_zero.mpr ((baseMap φ).injective he)

theorem constMap (hc : ∀ a,d (ι a) = 0) :
    ∀ a,h.deriv (((baseMap φ).comp ι) a) = 0 := by
  intro a
  have he : h.deriv (baseMap φ (ι a)) = baseMap φ (d (ι a)) := h.orbit.base _
  rw [RingHom.comp_apply,he,hc,map_zero]

theorem constants (hc : ∀ a,d (ι a) = 0) (hu : d u = 1) :
    coeffDer h.deriv h.num = 0 ∧ coeffDer h.deriv h.den = 0 := by
  obtain ⟨ha,hb⟩ := h.fixed hu
  constructor <;> simp only [num,den,Duo.mixP,Duo.mixQ,map_add,Derivation.leibniz,ha,hb,
    coeffDer_map _ (h.constMap hc),smul_zero,zero_add]

end ListReconstruction
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : ListRate} {u : E} {ι : K →+* E}

variable {f : ListFamily} {b : f.Basis}

variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}

structure ListPhysical (δ : Derivation ℤ F F) (v z : F) (P Q : Polynomial F) : Prop where
  deriv : δ v = 1
  left : coeffDer δ P = 0
  right : coeffDer δ Q = 0
  live : eval v Q ≠ 0
  value : eval v P = z * eval v Q
  num : P.natDegree ≤ 233408
  den : Q.natDegree ≤ 102332

namespace ListReconstruction
variable (h : ListReconstruction φ b ι u M d n x)

theorem pair_deg :
    h.A.natDegree = h.pair_list.A.natDegree ∧ h.B.natDegree = h.pair_list.B.natDegree :=
  ⟨back_degree _ _ h.normalizer _,back_degree _ _ h.normalizer _⟩

theorem fit (hx : x ≤ 36798) : Fit 131076 233408 h.num h.den := by
  let g := b.lift ((baseMap φ).comp ι)
  apply g.fitL.combine g.fitR h.A h.B
  · change b.a + h.A.natDegree ≤ _
    rw [h.pair_deg.1]
    have := b.leftSize
    have := h.pair_list.capA
    have := h.upper
    omega
  · change b.b + h.B.natDegree ≤ _
    rw [h.pair_deg.2]
    have := b.rightSize
    have := h.pair_list.capB
    have := h.upper
    omega

theorem physical (hc : ∀ a,d (ι a) = 0) (hu : d u = 1)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) (hx : x ≤ 36798) :
    ListPhysical h.deriv (baseMap φ u) (φ (MvPolynomial.X M.value)) h.num h.den := by
  obtain ⟨ha,hb⟩ := h.constants hc hu
  have hq := h.unit hf hn
  have hz : h.den ≠ 0 := fun he => hq (by rw [he,eval_zero])
  have hh := (h.fit hx).den.resolve_left hz
  exact ⟨h.center hu,ha,hb,hq,h.value hf hn,(h.fit hx).num,by omega⟩

end ListReconstruction
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 4) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 4)}
  {n a k x s : ℕ} {w : Fin 4 → ℕ} {r : ListRate} {u : E} {ι : K →+* E}

variable {f : ListFamily} {b : f.Basis}

variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}

variable {i j : ℕ}

theorem rawJet_degree_list (hp : P.natDegree ≤ 233408) (hq : Q.natDegree ≤ 102332)
    (i : ℕ) : (rawJet P Q i).natDegree ≤ 131076 + (i+1)*102332 := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    rw [rawJet,Nat.succ_mul]
    apply (natDegree_sub_le ..).trans
    have hd := natDegree_derivative_le (rawJet P Q i)
    have he := natDegree_derivative_le Q
    apply max_le
    · exact (natDegree_mul_le ..).trans (by omega)
    · exact (natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
        (by omega))

theorem rawJet_value_list (h : ListPhysical δ v z P Q) (i : ℕ) :
    eval v (rawJet P Q i) = (δ^[i] z) * (eval v Q)^(i+1) := by
  induction i with
  | zero => rw [rawJet,pow_one,Function.iterate_zero_apply,h.value]
  | succ i ih =>
    have he := congrArg δ ih
    rw [const_eval h.deriv (rawJet_fixed h.left h.right i),Derivation.leibniz,
      Derivation.leibniz_pow,const_eval h.deriv h.right,smul_eq_mul,nsmul_eq_mul,
      smul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
    rw [rawJet,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,he,ih,Function.iterate_succ_apply']
    push_cast
    ring

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

theorem ListPhysical.new_live (h : ListPhysical δ₀ v x P Q) : κ Q ≠ 0 :=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun he =>
    h.live (by rw [he,eval_zero])

theorem ListPhysical.fresh_trajectory (h : ListPhysical δ₀ v x P Q) (hd : NaturalDeriv F δ) :
    ListPhysical δ (κ Polynomial.X) (κ P / κ Q) (P.map (lifted H)) (Q.map (lifted H)) := by
  refine ⟨hd.var,coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _,
    ?_,?_,(natDegree_map_le ..).trans h.num,(natDegree_map_le ..).trans h.den⟩
  · rw [fresh_eval]
    exact h.new_live
  · rw [fresh_eval,fresh_eval,div_mul_cancel₀ _ h.new_live]

theorem ListPhysical.new_value (h : ListPhysical δ₀ v x P Q) (hd : NaturalDeriv F δ) (i : ℕ) :
    newJet H P Q i = δ^[i] (κ P / κ Q) := by
  have hh := rawJet_value_list (h.fresh_trajectory hd) i
  rw [←rawJet_map,fresh_eval,fresh_eval] at hh
  exact (div_eq_iff (pow_ne_zero _ h.new_live)).mpr hh

theorem ListPhysical.same_jet (h : ListPhysical δ₀ v x P Q) (i : ℕ) :
    Same v (δ₀^[i] x) (newJet H P Q i) := by
  refine ⟨rawJet P Q i,Q^(i+1),?_,?_,?_⟩
  · rw [eval_pow]
    exact pow_ne_zero _ h.live
  · rw [eval_pow]
    exact rawJet_value_list h i
  · rw [newJet,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)]

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

variable {r : σ → ℕ} {N g : ℕ}

theorem ListPhysical.jet_cleared (h : ListPhysical δ₀ v x P Q) (i : ℕ) :
    Cleared δ₀ v Q (i+1) 131076 (δ₀^[i] x) (newJet H P Q i) :=
  ⟨rawJet P Q i,rawJet_fixed h.left h.right _,rawJet_degree_list h.num h.den _,
    rawJet_value_list h _,(div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)).symm⟩

theorem clear_product_list [Fintype σ]
    (hc : ∀ j,Cleared δ₀ v Q (r j+1) 131076
      (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j))) (a : σ →₀ ℕ) :
    Cleared δ₀ v Q (a.degree+Finsupp.weight r a) (131076*a.degree)
      (φ (∏ j,MvPolynomial.X j ^ a j)) (ψ (∏ j,MvPolynomial.X j ^ a j)) := by
  rw [map_prod,map_prod]
  simp_rw [map_pow]
  have h := Cleared.prod (s:=univ) (fun j _ => (hc j).pow (a j))
  have he : a.degree = ∑ j,a j := by
    rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
    simp
  rw [Finsupp.weight_eq_sum,he]
  simp only [mul_add,mul_one,sum_add_distrib,←sum_mul] at h
  rw [add_comm,mul_comm 131076]
  exact h

def ListSheet (r : σ → ℕ) (N g : ℕ) (R : MvPolynomial σ (Polynomial k)) :=
  Height 131076 g R ∧ ∀ a ∈ R.support, a.degree+Finsupp.weight r a ≤ N

theorem clear_terms_list [Fintype σ] {R : MvPolynomial σ (Polynomial k)}
    (hc : ∀ p : Polynomial k,Cleared δ₀ v Q 0 p.natDegree
      (φ (MvPolynomial.C (ν p))) (ψ (MvPolynomial.C (ν p))))
    (hv : ∀ j,Cleared δ₀ v Q (r j+1) 131076
      (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))
    (hQ : coeffDer δ₀ Q = 0) (hd : Q.natDegree ≤ 102332)
    (h : ListSheet r N g R) :
    Cleared δ₀ v Q N g (φ (MvPolynomial.map ν R)) (ψ (MvPolynomial.map ν R)) := by
  rw [MvPolynomial.as_sum R,map_sum,map_sum,map_sum]
  refine Cleared.sum fun a ha => ?_
  rw [MvPolynomial.map_monomial,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
    map_mul,map_mul]
  have he := (hc (R.coeff a)).mul (clear_product_list hv a)
  rw [zero_add] at he
  exact (he.mono (h.1 a ha)).pad (h.2 a ha) hQ hd

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}

structure ListOldPoint (k : Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
    (φ : MvPolynomial Coord E →+* F) (δ₀ : Derivation ℤ F F) (P Q : Polynomial F) : Prop where
  old : ListPhysical δ₀ (baseMap φ (algebraMap (Polynomial k) E Polynomial.X))
    (φ (MvPolynomial.X 0)) P Q
  scale : ∀ a : k, baseMap φ (lifted E a) = algebraMap k F a
  fixed : ∀ a : k, δ₀ (algebraMap k F a) = 0
  jets : ∀ i : Coord, φ (MvPolynomial.X i) = δ₀^[i.val] (φ (MvPolynomial.X 0))

variable [Algebra E H] [Algebra k F]
variable (h : ListOldPoint k φ δ₀ P Q) (hf : Fresh k F E H)

include h hf in
theorem ListOldPoint.specialize :
    RingHom.ker (newPoint E H P Q).toRingHom ≤ RingHom.ker φ := by
  refine same_prime (v:=baseMap φ (ν Polynomial.X)) (fun a => ?_) (fun i => ?_)
  · change Same _ _ (newPoint E H P Q (MvPolynomial.C a))
    rw [show newPoint E H P Q (MvPolynomial.C a) = algebraMap E H a from
      (newPoint E H P Q).commutes _]
    exact hf.same (baseMap φ) h.scale a
  · change Same _ _ (newPoint E H P Q (MvPolynomial.X i))
    rw [h.jets i,newPoint_var]
    exact h.old.same_jet i

include h hf in
theorem ListOldPoint.lift (R : MvPolynomial Coord (Polynomial k))
    (hR : ListSheet Fin.val N g R) (hs : φ (MvPolynomial.map ν R) = 0)
    (hn : ∀ i < g+N*102332,(i+1:F) ≠ 0) :
    newPoint E H P Q (MvPolynomial.map ν R) = 0 := by
  have hq : Q ≠ 0 := fun hh => h.old.live (by rw [hh,eval_zero])
  refine Cleared.continue_value (clear_terms_list (φ:=φ)
    (ψ:=(newPoint E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
    h.old.deriv hq hn hs
  · intro p
    refine ⟨p.map (algebraMap k F),coeffDer_map _ h.fixed _,?_,?_,?_⟩
    · exact (natDegree_map_le ..).trans (by omega)
    · rw [pow_zero,mul_one,same_map (baseMap φ) h.scale]
      rfl
    · rw [pow_zero,mul_one,←hf]
      exact ((newPoint E H P Q).commutes _).symm
  · intro j
    change Cleared _ _ _ _ _ _ (newPoint E H P Q (MvPolynomial.X j))
    rw [h.jets j,newPoint_var]
    exact h.old.jet_cleared _

end Aster71
end
end
end UnitBevelPlans

section UnitScalarJointBridge
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}

variable {R : MvPolynomial Coord E}

variable [Algebra k F] [Algebra E H]

theorem ListOldPoint.orbit (h : ListOldPoint k φ δ₀ P Q)
    (hf : Fresh k F E H) (he : NaturalDeriv k d) (hd : NaturalDeriv F δ)
    (hR : newPoint E H P Q R = 0) (hs : φ (pderiv 3 R) ≠ 0) :
    Orbit (newPoint E H P Q).toRingHom (scalarMotion d R) d δ := by
  let g := newPoint E H P Q
  have hp : g (pderiv 3 R) ≠ 0 := fun h' => hs (h.specialize hf h')
  have hD : g (scalarMotion d R).D ≠ 0 := by
    change g (pderiv 3 R*pderiv 3 R) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hp hp
  refine orbit_last ?_ ?_ hR hp (scalar_fixed ..) hD (scalar_rate ..)
  · intro c
    change δ (g (C c)) = g (C (d c))
    have hc (a : E) : g (C a) = algebraMap E H a := g.commutes a
    rw [hc,hc,hf.deriv he hd]
  · intro i hi
    change g ((scalarMotion d R).v i) = g (scalarMotion d R).D*δ (g (MvPolynomial.X i))
    rw [scalar_next _ _ i hi,map_mul]
    congr 1
    unfold g
    rw [newPoint_var,newPoint_var,h.old.new_value hd,h.old.new_value hd]
    exact Function.iterate_succ_apply' _ _ _

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

structure ListFixedPair (δ : Derivation ℤ H H) (b : f.Basis) (A B : Polynomial H) (y : ℕ) : Prop where
  neA : A ≠ 0
  neB : B ≠ 0
  coprime : IsCoprime A B
  capA : A.natDegree ≤ y+b.d
  capB : B.natDegree+b.d ≤ y
  full : A.natDegree = y+b.d ∨ B.natDegree+b.d = y
  left : coeffDer δ A = 0
  right : coeffDer δ B = 0

theorem ListReconstruction.mapped_pair (h : ListReconstruction φ b ι u M d n s)
    (hd : NaturalDeriv F δ) :
    ListFixedPair δ b (h.A.map (lifted H)) (h.B.map (lifted H)) h.size := by
  let ρ : Polynomial F →+* Polynomial H := mapRingHom (lifted H)
  have ha : (h.A.map (lifted H)).natDegree = h.pair_list.A.natDegree :=
    (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.A).trans h.pair_deg.1
  have hb : (h.B.map (lifted H)).natDegree = h.pair_list.B.natDegree :=
    (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.B).trans h.pair_deg.2
  exact ⟨(Polynomial.map_ne_zero h.neA), (Polynomial.map_ne_zero h.neB),
    h.coprime.map ρ,ha.trans_le h.pair_list.capA,by rw [hb];exact h.pair_list.capB,
    by rw [ha,hb];exact h.pair_list.full,
    coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _⟩

theorem ListFixedPair.candidate (h : ListFixedPair δ b A B y)
    (r : Orbit ψ M d δ)
    (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i,nodeAt ι u i ≠ 0)
    (hm : ∀ a, ψ (MvPolynomial.X M.value) ≠ baseMap ψ a)
    (hn : 0 < n)
    (he : eval (baseMap ψ u) (b.mixP ((baseMap ψ).comp ι) A B) =
      ψ (MvPolynomial.X M.value)*eval (baseMap ψ u) (b.mixQ ((baseMap ψ).comp ι) A B)) :
    ∃ p : ListProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
      p.A = taylor (baseMap ψ u) A ∧ p.B = taylor (baseMap ψ u) B := by
  let T := taylorAlgHom (baseMap ψ u)
  have hd : δ (baseMap ψ u) = 1 := by
    have h' : δ (baseMap ψ u) = baseMap ψ (d u) := r.base _
    rw [h',hu,map_one]
  have hi : Function.Injective T := (taylorEquiv _).injective
  have hT (P : Polynomial H) : (T P).natDegree = P.natDegree := natDegree_taylor ..
  refine ⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
    h.coprime.map T.toRingHom,(hT _).trans_le h.capA,
    by rw [hT];exact h.capB,by rw [hT,hT];exact h.full,?_⟩,rfl,rfl⟩
  have horizontal (P : Polynomial H) (hP : coeffDer δ P = 0) :
      Horizontal δ (n-1) (T P) := by
    apply Horizontal.of_zero
    change sweep δ (taylor _ P) = 0
    rw [translate_sweep hd,hP,map_zero]
  have hh := ((r.horizontal_row hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
    ((r.horizontal_row hc hu hchar b.R b.S).mul (horizontal _ h.right))
  have hl : ∀ i < n-1,(i+1:H) ≠ 0 := by
    intro i hi
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap ψ) (baseMap ψ).injective).mpr (hchar i (by omega))
  have h₀ := b.source_generic ι u hf (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) r.denom (by rw [Motion.flow];exact hm) hn
  have hc' := hh.extend_order
  rw [Nat.sub_add_cancel hn] at hc'
  refine hc' ?_ hl
  unfold row
  rw [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
  have ht (P : Polynomial H) : eval 0 (T P) = eval (baseMap ψ u) P := by
    change eval _ (taylor _ _) = _
    rw [taylor_eval,zero_add]
  have hP : eval 0 ((b.shift ι u).P.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.P.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.P
  have hQ : eval 0 ((b.shift ι u).Q.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.Q.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.Q
  have hR : eval 0 ((b.shift ι u).R.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.R.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.R
  have hS : eval 0 ((b.shift ι u).S.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.S.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.S
  simp only [ht,Motion.flow,hP,hQ,hR,hS]
  simp only [Duo.mixP,Duo.mixQ,eval_add,eval_mul] at he
  linear_combination he

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : ListRate} {W : Coord → ℕ} {l : ℕ}

structure ListContinued (ψ : MvPolynomial Coord E →+* H) (b : f.Basis)
    (ι : K →+* E) (u : E) (M : Motion E Coord) (d : Derivation ℤ E E)
    (A B : Polynomial H) (y n : ℕ) : Prop where
  denom : ψ M.D ≠ 0
  moving : ∀ a, ψ (MvPolynomial.X M.value) ≠ baseMap ψ a
  fresh : ∀ i,nodeAt ι u i ≠ 0
  pair : ∃ p : ListProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
      p.A = taylor (baseMap ψ u) A ∧ p.B = taylor (baseMap ψ u) B

theorem ListContinued.block [Infinite E] (g : ListContinued ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      Fits ψ W (l*(51000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.capB
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : ListRate} {W : Coord → ℕ} {l : ℕ}

theorem ListContinued.singular (g : ListContinued ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.check_list d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.capB
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  exact (hh.presents.square_zero (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : ListRate} {W : Coord → ℕ} {l : ℕ}

variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}

theorem ListReconstruction.fresh_value
    (g : ListReconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den) :
    eval (baseMap θ.toRingHom (ν Polynomial.X))
      (b.mixP ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) =
    θ.toRingHom (MvPolynomial.X M.value) *
      eval (baseMap θ.toRingHom (ν Polynomial.X))
      (b.mixQ ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) := by
  rw [base_is,Duo.mixP,Duo.mixQ,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
  exact (div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)

theorem ListReconstruction.continued
    (g : ListReconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (he : NaturalDeriv k d) (hd : NaturalDeriv F δ)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0) (hn : 0 < n)
    (hchar : ∀ i,i+1 < n → (i+1:E) ≠ 0)
    (hor : Orbit θ.toRingHom M d δ)
    (hker : RingHom.ker θ.toRingHom ≤ RingHom.ker φ)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den) :
    ListContinued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n := by
  have hm (a : E) : θ.toRingHom (MvPolynomial.X M.value) ≠ baseMap θ.toRingHom a := by
    intro hh
    apply g.moving a
    have hr : MvPolynomial.X M.value-MvPolynomial.C a ∈ RingHom.ker θ.toRingHom := by
      rw [RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr hh
    have hh' := RingHom.mem_ker.mp (hker hr)
    rw [map_sub] at hh'
    exact sub_eq_zero.mp hh'
  have hQ : κ g.den ≠ 0 :=
    (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hn (by rw [h',eval_zero])
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,he.constant]
  exact ⟨hor.denom,hm,hf,(g.mapped_pair hd).candidate hor hι he.var hchar hf hm hn
    (g.fresh_value h hc hi hQ hθ)⟩

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : ListRate} {W : Coord → ℕ} {l : ℕ}

variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}

local notation "β₀" => algebraMap E H

theorem ListReconstruction.ratio (g : ListReconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den)
    (hg : ListContinued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n) :
    ∃ x y : H,Aff E (θ (MvPolynomial.X M.value)) x ∧ Aff E (θ (MvPolynomial.X M.value)) y ∧
      y*(κ g.A/κ g.B) = x ∧ y ≠ 0 := by
  have hh : κ g.num = θ (MvPolynomial.X M.value)*κ g.den := by
    rw [hθ,div_mul_cancel₀ _ hQ]
  have hm := hg.moving
  rw [base_is] at hm
  unfold num den Duo.mixP Duo.mixQ at hh
  simp only [map_add,map_mul,h.lift_entry _ (h.const_map hc hi)] at hh
  exact aff_ratio _ _ _ _ _ _ _ hm
    ((b.shift ι (ν Polynomial.X)).unit_at_zero hg.fresh)
    ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : ListRate} {W : Coord → ℕ} {l : ℕ}

variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}

variable {e a : ℚ}

theorem ListReconstruction.rank [Infinite E] (g : ListReconstruction φ b ι (ν Polynomial.X) M d n r.x)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den)
    (hg : ListContinued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n)
    (hr : r.Valid b.d) (hk : l = 1000000) (hn : 2*r.x+l ≤ n)
    (hW : M.Small W s) (hw : ∀ j,j ≠ M.value → 1 ≤ W j) (hs : 0 < s)
    (hp : RingHom.ker θ.toRingHom = RingHom.ker φ)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((51000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  obtain ⟨x,y,hx,hy,hxy,hy'⟩ := g.ratio h hc hi hQ hθ hg
  have hu : κ g.B*(κ g.A / κ g.B) = κ g.A :=
    mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
  have h1 : 1 ∈ tableSpace k g.A g.B :=
    Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
  have hi' := h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
    (show 0 < l by omega) (hg.block hr hk g.upper hn hW)
  rw [hp] at hi'
  have hh : Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
      (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff := by
    rw [←hm]
    exact ⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
      fun _ h => h.ge⟩
  exact cap_from_increment (k:=l) (D:=51000*s) (by positivity) hi' hh he ha

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : ListRate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

def ListShortEq (k : Type) [Field k] [Algebra (Polynomial k) E]
    (R : MvPolynomial Coord E) : Prop :=
  ∃ (S : MvPolynomial Coord (Polynomial k)) (N g : ℕ),
    ListSheet Fin.val N g S ∧ g + N*102332 < 2130706433 ∧
    R = MvPolynomial.map (algebraMap (Polynomial k) E) S

variable [Algebra k F] [Algebra E H]

theorem ListOldPoint.extend (h : ListOldPoint k φ δ₀ P Q) (hf : Fresh k F E H)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hR : R ∈ RingHom.ker φ) (hr : ListShortEq k R) :
    R ∈ RingHom.ker (newPoint E H P Q).toRingHom := by
  obtain ⟨S,N',g',hs,hn,rfl⟩ := hr
  refine h.lift hf S hs hR ?_
  intro i hi
  have hh := (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr
    (hchar i (by omega))
  rwa [map_add,map_natCast,map_one] at hh

end Aster71
end
end
end UnitScalarJointBridge

section UnitScalarJointRamp
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000

section

noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {f : ListFamily} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}

structure ListSites (f : ListFamily) (P : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (T : Finset K) (u : K → σ → E) (F : I → MvPolynomial σ E) : Prop where
  labels : T ⊆ f.labels
  entry : ∀ i,F i ∈ V
  generate : ∀ z ∈ T,∀ c : Finset I,102333 ≤ c.card →
    forms V ≤ P ⊔ siteIdeal F c ⊔ thick (u z) 1*forms V
  dead : ∀ z ∈ T,∀ i ∈ f.misses z,F i ∈ P ⊔ thick (u z) 1*forms V
  point : ∀ z ∈ T,∃ l U,U ≤ V ∧
    LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)

theorem ListFamily.many_misses (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hn : y ≠ z)
    (b : Finset I) (hb : b ⊆ f.hits z) (he : b.card=159810) :
    26635 ≤ (b ∩ f.misses y).card := by
  have hu : b ∩ f.hits y ⊆ f.hits z ∩ f.hits y := inter_subset_inter hb (Subset.refl _)
  have hh := (card_le_card hu).trans (f.pair_hits hz hy hn.symm)
  have ha := card_inter_add_card_sdiff b (f.hits y)
  rw [ListFamily.misses,←sdiff_eq_inter_compl]
  omega

theorem ListFamily.large_set (f : ListFamily) (z : K) (c : Finset I) (hc : c ⊆ f.hits z)
    (hs : (f.hits z).card < c.card+159810) : 102333 ≤ (c ∪ f.misses z).card := by
  have hd : Disjoint c (f.hits z)ᶜ := Finset.disjoint_left.mpr fun _ hi hi' =>
    mem_compl.mp hi' (hc hi)
  rw [ListFamily.misses,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
  omega

theorem ListSites.separate (h : ListSites f P V T u F) :
    ∃ L : ℕ,∀ t n : ℕ,7*t+L ≤ n → Separates P (forms V ^ n) (V^n) T u t := by
  apply Layered.separate
  intro z hz
  obtain ⟨l,U,hu,hg⟩ := h.point z hz
  obtain ⟨n,hn⟩ : ∃ n : ℕ,n=159810 := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t : ℕ,t=26635 := ⟨_,rfl⟩
  refine ⟨l,U,picks F (f.hits z) n,hu,?_,hg,?_,?_⟩
  · rw [←hn]
    exact picks_sub h.entry (f.hits z) n
  · rw [←hn]
    exact picks_generate (n:=n) (s:=f.hits z) h.entry fun c hc hs =>
      omit_sites (h.generate z hz _ (f.large_set _ _ hc (by rwa [←hn]))) (h.dead z hz)
  · intro y hy h'
    rw [←hn,←ht,lands,thick_eq_pow]
    exact picks_vanish (n:=n) (s:=f.hits z) (t:=t) h.entry (h.dead y hy)
      (fun b hb he => by
        rw [ht]
        exact ListFamily.many_misses (h.labels hz) (h.labels hy) h' b hb (he.trans hn))

end Aster71
end
end

section

noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {f : ListFamily} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}

variable {p q : Polynomial (MvPolynomial σ E)} {w : Polynomial E}
  {i : ℕ} {c : E} {φ : MvPolynomial σ E →+* E} {m : ℕ}

variable {L : MvPolynomial σ E} {H : ℕ → MvPolynomial σ E}

section
variable (h : LocalData P x p q w L H n)
include h

end
variable {ρ : K →+* E} {v : E}

theorem local_dead_list
    (h : LocalData P x p q (translate ρ v (f.g z)) L H n)
    (i : I) (hi : i ∈ f.misses z)
    (hc : gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ P) :
    gridValue ρ v q i ∈ P ⊔ thick x 1*forms (pool p q) := by
  let a := ρ (f.r i)-ρ (eval (P1.node i) (f.g z))
  have ha : a ≠ 0 := sub_ne_zero.mpr fun h' =>
    f.mem_misses.mp hi (ρ.injective h'.symm)
  have he := eval_in_ideal h.inside (nodeAt ρ v i)
  rw [wrong,eval_sub,eval_mul,eval_map_apply,nodeAt,translate_eval] at he
  have hh : gridValue ρ v q i * MvPolynomial.C a ∈ P ⊔ thick x 1*forms (pool p q) := by
    have ht := sub_mem he (Ideal.mem_sup_left hc)
    simp only [gridValue,nodeAt] at ht ⊢
    unfold a
    rw [map_sub MvPolynomial.C (ρ (f.r i)),mul_sub]
    rwa [sub_sub_sub_cancel_left] at ht
  have hu := Ideal.mul_mem_right (MvPolynomial.C (a⁻¹)) _ hh
  rwa [mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,mul_one] at hu

theorem local_sites_list (ht : T ⊆ f.labels)
    (hh : ∀ z ∈ T,∃ L H,LocalData P (u z) p q (translate ρ v (f.g z)) L H n)
    (hc : ∀ i,gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ P) :
    ListSites f P (pool p q) T u (gridValue ρ v q) := by
  refine ⟨ht,fun i => eval_in_space (pool_right p q) _,?_,?_,?_⟩
  · intro z hz c hc
    obtain ⟨L,H,h⟩ := hh z hz
    have hd : q.natDegree < c.card := lt_of_le_of_lt h.small hc
    exact pool_residue h.inside (eval_generates (nodeAt_inj ρ v) hd)
  · intro z hz i hi
    obtain ⟨L,H,h⟩ := hh z hz
    exact local_dead_list h i hi (hc i)
  · intro z hz
    obtain ⟨L,H,h⟩ := hh z hz
    exact h.point

variable [Fintype σ] {G : Type} [Field G] {π : MvPolynomial σ E →+* G}
  {M : Motion E σ} {d : Derivation ℤ E E}

theorem at_regular_list (hM : M.Regular d x) (hd : π M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i * w.coeff i)
    (hc : CoveredRows (RingHom.ker π) x M d w n)
    (h : ∀ i<n,π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i)
    (hp : p.natDegree ≤ 233408) (hq : q.natDegree ≤ 102332) (hw' : w.natDegree ≤ 131075)
    (hn : 233408 < n) :
    LocalData (RingHom.ker π) x p q w (M.D^n) (rawError M d w n) n := by
  refine ⟨hq,?_,by omega,?_,rawError_zero hw,hc.enough,fun i hi =>
    cleared_convolution hd w i hi (h i hi)⟩
  · have h' : (w.map (MvPolynomial.C (σ:=σ))).natDegree ≤ 131075 := (natDegree_map_le ..).trans hw'
    exact (natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt hn)
      ((natDegree_mul_le ..).trans_lt (by omega)))
  · rw [map_pow]
    exact pow_ne_zero _ hM.unit

end Aster71
end
end

section

noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 4) E)} {g : MvPolynomial (Fin 4) E}
  {x : Fin 4 → E} {q t n d : ℕ} {a b : ℚ}

variable {f : ListFamily} {T : Finset K} {u : K → Fin 4 → E}
  {V U : Submodule E (MvPolynomial (Fin 4) E)} {z y : K} {F : I → MvPolynomial (Fin 4) E}

variable {p q : Polynomial (MvPolynomial (Fin 4) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}

variable {L : MvPolynomial (Fin 4) E} {H : ℕ → MvPolynomial (Fin 4) E}

variable {G : Type} [Field G] {π : MvPolynomial (Fin 4) E →+* G}
  {M : Motion E (Fin 4)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}

variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}

namespace ListReconstruction
variable (r : ListReconstruction π b ρ v M d n s)
def tp := taylor (baseMap π v) r.num
def tq := taylor (baseMap π v) r.den

theorem shifted_contact :
    Polynomial.X^n ∣ r.tp - r.tq * unwind π M.D (M.flow d) n := by
  let U := unwind π M.D (M.flow d) n
  have hh : r.tp - r.tq * U = C r.pair_list.A.leadingCoeff⁻¹ *
      (row π ρ v U b.P b.Q*r.pair_list.A + row π ρ v U b.R b.S*r.pair_list.B) := by
    simp only [tp,tq,num,den,Duo.mixP,Duo.mixQ,row,translate,A,B,back,
      map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
      Polynomial.map_map]
    ring
  exact hh.symm ▸ dvd_mul_of_dvd_right r.pair_list.contact _

theorem shifted_grid (i : I) :
    eval (baseMap π (nodeAt ρ v i)) r.tp =
      eval (baseMap π (nodeAt ρ v i)) r.tq * baseMap π (ρ (f.r i)) := by
  simp only [tp,tq,taylor_eval,nodeAt,map_sub,sub_add_cancel]
  change eval (((baseMap π).comp ρ) (P1.node i)) _ =
    eval (((baseMap π).comp ρ) (P1.node i)) _ * ((baseMap π).comp ρ) (f.r i)
  simp only [num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,eval_map_apply,
    b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
  ring

theorem lifted_contact (h : LiftsPair π p q r.tp r.tq c₀) (i : ℕ) (hi : i < n) :
    π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i := by
  have he := Polynomial.X_pow_dvd_iff.mp r.shifted_contact i hi
  rw [coeff_sub,sub_eq_zero] at he
  rw [←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]

theorem lifted_grid (h : LiftsPair π p q r.tp r.tq c₀) (i : I) :
    gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ RingHom.ker π := by
  rw [RingHom.mem_ker,map_sub,map_mul,gridValue,gridValue,←eval_map_apply,←eval_map_apply,
    h.left,h.right,eval_mul,eval_mul,eval_C]
  change c₀*eval (baseMap π (nodeAt ρ v i)) r.tp -
    c₀*eval (baseMap π (nodeAt ρ v i)) r.tq * baseMap π (ρ (f.r i)) = 0
  rw [r.shifted_grid,mul_assoc,sub_self]

theorem sites {a₀ : Fin 4} (h : LiftsPair π p q r.tp r.tq c₀)
    (hjet : ListJetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees π M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hs : s ≤ 36798) (hn : 233408 < n) :
    ListSites f (RingHom.ker π) (pool p q) T u (gridValue ρ v q) := by
  have hphy := r.physical hjet.constant hjet.unit hjet.fresh (by omega : 0<n) hs
  have hp : p.natDegree ≤ 233408 := h.psize.trans (by rw [tp,natDegree_taylor];exact hphy.num)
  have hq : q.natDegree ≤ 102332 := h.qsize.trans (by rw [tq,natDegree_taylor];exact hphy.den)
  apply local_sites_list (n:=n) hjet.inside _ (r.lifted_grid h)
  intro z hz
  have hw := (hreg z hz).run (fun i => (translate ρ v (f.g z)).coeff i)
    (by rw [hval];exact hjet.init _ hz)
    (translated_derivative hjet.constant hjet.unit (f.g z)) hjet.char
  have ho := r.orbit.covers hjet.char (by omega : 4 ≤ n) (hx _ hz)
    (hreg z hz).unit hw (hsee _ hz)
  have hw' : (translate ρ v (f.g z)).natDegree ≤ 131075 := by
    rw [translate,natDegree_taylor]
    exact (natDegree_map_le ..).trans (f.degree (hjet.inside hz))
  exact ⟨_,_,at_regular_list (hreg z hz) r.orbit.denom hw ho (r.lifted_contact h) hp hq hw' hn⟩

end ListReconstruction
end Aster71
end
end

section

noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 4) E)} {g : MvPolynomial (Fin 4) E}
  {x : Fin 4 → E} {q t n d : ℕ} {a b : ℚ}

variable {f : ListFamily} {T : Finset K} {u : K → Fin 4 → E}
  {V U : Submodule E (MvPolynomial (Fin 4) E)} {z y : K} {F : I → MvPolynomial (Fin 4) E}

variable {p q : Polynomial (MvPolynomial (Fin 4) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}

variable {L : MvPolynomial (Fin 4) E} {H : ℕ → MvPolynomial (Fin 4) E}

variable {G : Type} [Field G] {π : MvPolynomial (Fin 4) E →+* G}
  {M : Motion E (Fin 4)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}

variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}

section
variable {k : Type} [Field k] [Algebra k E] [Algebra k G] [Algebra E G]
  [IsScalarTower k E G] {θ : MvPolynomial (Fin 4) E →ₐ[E] G}
  {a₀ : Fin 4}

theorem ListSites.cover (h : ListSites f (RingHom.ker θ.toRingHom) V T u F)
    (h0 : ∃ p ∈ V,θ p ≠ 0)
    (hc : c₀ ≠ 0) (hw : ∀ p ∈ V,c₀*θ p ∈ tableSpace E A₀ B₀) :
    Covered (RingHom.ker θ.toRingHom) T u (coeffRank k A₀ B₀) := by
  obtain ⟨l,hl⟩ := h.separate
  refine ⟨l,fun t n hn => ?_⟩
  let L := (LinearMap.mul E G (c₀^n)).comp θ.toLinearMap
  have hk : LinearMap.ker L ≤ (RingHom.ker θ.toRingHom).restrictScalars E := by
    intro p hp
    change c₀^n * θ p = 0 at hp
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hc)
  have hr : FiniteDimensional E ↥(tableSpace E A₀ B₀ ^ n : Submodule E G) :=
    Fresh.table_finite _ _ _ _
  obtain ⟨W,hW,hb,hh⟩ := (hl t n hn).smaller hk (powered_image θ c₀ hw n)
  refine ⟨_,W,?_,hW,hb.trans (coeff_rank_tower k E _ _ n),hh⟩
  obtain ⟨p,hp,he⟩ := h0
  intro h'
  exact he ((RingHom.ker_isPrime θ.toRingHom).mem_of_pow_mem n
    (h' (Ideal.pow_mem_pow (forms_mem hp) _)))

namespace ListReconstruction

variable (r : ListReconstruction θ.toRingHom b ρ v M d n s)

theorem lifted_span (h : LiftsPair θ.toRingHom p q r.tp r.tq c₀) :
    ∀ g ∈ pool p q,c₀⁻¹*θ g ∈ tableSpace E r.A r.B := by
  let L := (LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
  change pool p q ≤ (tableSpace E r.A r.B).comap L
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · change c₀⁻¹*θ.toRingHom (p.coeff i) ∈ tableSpace E r.A r.B
    rw [←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
    rw [tp,num,Duo.mixP,base_is]
    exact mix_in_table _ _ _ _ _ _ _
  · change c₀⁻¹*θ.toRingHom (q.coeff i) ∈ tableSpace E r.A r.B
    rw [←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
    rw [tq,den,Duo.mixQ,base_is]
    exact mix_in_table _ _ _ _ _ _ _

theorem cover_theta (hjet : ListJetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees θ.toRingHom M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
    (hs : s ≤ 36798) (hn : 233408 < n) :
    Covered (RingHom.ker θ.toRingHom) T u (coeffRank k r.A r.B) := by
  obtain ⟨p,q,c,h⟩ := r.clear.lifts_pair r.tp r.tq
  apply (r.sites h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.lifted_span h)
  refine ⟨q.coeff 0,pool_right p q 0,?_⟩
  change θ.toRingHom (q.coeff 0) ≠ 0
  rw [←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
  exact mul_ne_zero h.unit (r.unit hjet.fresh (by omega))

end ListReconstruction
end

section
variable {a₀ : Fin 4}
variable {k₀ : Type} [Field k₀] [Algebra k₀ G]

theorem ListReconstruction.covered (r : ListReconstruction π b ρ v M d n s)
    (κ : k₀ →+* E)
    (hκ : ∀ c : k₀,baseMap π (κ c) = algebraMap k₀ G c)
    (hjet : ListJetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees π M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hs : s ≤ 36798) (hn : 233408 < n) :
    Covered (RingHom.ker π) T u (coeffRank k₀ r.A r.B) := by
  letI := κ.toAlgebra
  letI := (baseMap π).toAlgebra
  letI : IsScalarTower k₀ E G := IsScalarTower.of_algebraMap_eq fun a => (hκ a).symm
  let θ₀ : MvPolynomial (Fin 4) E →ₐ[E] G := {π with commutes' := fun _ => rfl}
  exact ListReconstruction.cover_theta (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end

end Aster71
end
end

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : ListFamily} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : ListRate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Graph
variable (G : Graph E)

theorem jet_list (h : ListJetData f ι u d j T 3 n) : ListJetData f ι u d (G.point ∘ j) T 2 n := by
  refine ⟨h.constant,h.unit,h.char,h.fresh,h.inside,h.values,h.init,fun z hz i hi => ?_⟩
  fin_cases i
  · exact h.aligned _ hz 0 (by decide)
  · exact h.aligned _ hz 1 (by decide)
  · contradiction
  · contradiction

end Graph
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : ListRate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable [Algebra k F] [Infinite E]

theorem ListReconstruction.graph_old (g : ListReconstruction φ b ι (ν Polynomial.X)
    (G.motion d) d n s) (he : NaturalDeriv k d)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hc' : ∀ a,d (ι a) = 0) (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hn : 0 < n) (hs : s ≤ 36798) :
    ListOldPoint k (Graph.jets φ g.deriv) g.deriv g.num g.den := by
  have hb : baseMap (Graph.jets φ g.deriv) = baseMap φ :=
    RingHom.ext fun c => Graph.jet_C c
  have hx : Graph.jets φ g.deriv (MvPolynomial.X 0) = φ (MvPolynomial.X 0) :=
    Graph.graph_jet g.orbit (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · rw [hb,hx]
    exact g.physical hc' he.var hf hn hs
  · rwa [hb]
  · intro c
    have hd : g.deriv (baseMap φ (lifted E c)) =
        baseMap φ (d (lifted E c)) := g.orbit.base _
    rw [←hc,hd,he.constant,map_zero]
  · intro i
    rw [hx,Graph.jet_X]

theorem ListReconstruction.graph_rank
    (g : ListReconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hW : (G.motion d).Small W s) (hw : ∀ j,j ≠ 0 → 1 ≤ W j) (hs : 0 < s)
    (hR : G.eqn ∈ RingHom.ker φ) (hR' : ListShortEq k G.law)
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ RingHom.ker φ →
      G.eqn ∈ I → (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((51000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  let H := FractionRing (Polynomial F)
  letI := (freshMap k E F H).toAlgebra
  have h : Fresh k F E H := fun p => freshMap_apply p
  obtain ⟨δ,hδ⟩ := natural_exists F H
  let θ₀ := newPoint E H g.num g.den
  let θ := θ₀.comp G.changeLast
  have hp : 0 < n := by omega
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,hd.constant]
  have ho := g.graph_old hd hc hι hf hp hr.bounds.2.2.1
  have hker : RingHom.ker θ.toRingHom ≤ RingHom.ker φ := by
    intro R h'
    have hh : Graph.jets φ g.deriv (G.changeLast R) = 0 := ho.specialize h h'
    have eq := RingHom.congr_fun (Graph.restore g.orbit hR) R
    exact eq.symm.trans hh
  have hgen : θ₀ G.law = 0 :=
    ho.extend h hchar (Graph.law_jet g.orbit) hR'
  have hsep : Graph.jets φ g.deriv (MvPolynomial.pderiv 3 G.law) ≠ 0 := by
    rw [G.pd_law,Graph.lowers g.orbit G.lower]
    exact g.orbit.denom
  have hor : Orbit θ.toRingHom (G.motion d) d δ :=
    Graph.from_scalar (ho.orbit h hd hδ hgen hsep) hgen
  have hθ : θ (MvPolynomial.X (G.motion d).value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den := by
    change newPoint E H _ _ (G.changeLast (MvPolynomial.X 0)) = _
    rw [G.change_X,ite_eq_right (by decide),newPoint_var]
    change newJet H g.num g.den 0 = _
    rw [newJet,rawJet,pow_one]
  have hQ : algebraMap (Polynomial F) H g.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h',eval_zero])
  have hg := g.continued h hc hi hd hδ hf hp
    (fun i hi' => hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
  apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
  change θ₀ (G.changeLast G.eqn) = 0
  rw [G.change_eqn,map_mul,hgen,mul_zero]

end Aster71
end
end
end UnitScalarJointRamp

section UnitScalarJointRows
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : ListFamily} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : ListRate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Graph
open Projection
variable {G : Graph E} {c : ℚ}

theorem Bounded.test_list [CharP E p] [Infinite E] (h : G.Bounded s v)
    (hB : B.S = four s) (hv : B.T = three v) (hs : s ≤ 18)
    (h₀ : 2000000 < p)
    (hh : Heavy B P T j s v l c r.graph)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n)
    (hJ : ListJetData f ι u d j T i n)
    (hm : ∀ z ∈ T, (G.motion d).Regular d (j z))
    (hG : G.eqn ∈ P) (hu : G.A ∉ P)
    (hf : ∃ I : Ideal (MvPolynomial Coord E),
      I.IsPrime ∧ I ≤ P ∧ G.eqn ∈ I ∧ (G.motion d).check_list d basis ι u n r.x ∉ I) :
    Tangent ((G.motion d).differential d) P ∧
      (G.motion d).check_list d basis ι u n r.x ∈ P := by
  have h₁ : (G.motion d).Small B.S s := by rw [hB];exact h.ordinary d
  have h₂ : (G.motion d).Small B.T v := by rw [hv];exact h.index d
  have ht := hh.singular_graph_list hr hn hJ hm rfl h₁ h₂
  refine ⟨?_,ht 0 (by decide)⟩
  have hq := base_dim hh.prime hh.dim_eq hG (by rwa [G.pd_eqn])
  let _ := hh.prime
  have hp : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨q,_,he⟩ := prime_surface hp hq
  obtain ⟨hd,hx,hx',_,_,_,hg,_⟩ := hr.bounds
  by_cases hdeg : q.totalDegree ≤ 31500
  · apply h.extend hh.prime hG hu he
    have hw : 0 < s := (h.pos.trans_le h.wide)
    have hv' := h.pos
    have hcost : Tariff B s v (Projection.lower E q) 63000 := by
      have hb : (Projection.lower E q).totalDegree ≤ 31500 := (totalDegree_rename_le _ _).trans hdeg
      constructor
      · rw [hB]
        exact (weight_ordinary (k:=s) (fun i => by fin_cases i <;> simp [four] <;> omega) _).mono
          (Nat.mul_le_mul_right _ (by omega))
      · rw [hv]
        apply (weight_ordinary (k:=2*v) (fun i => by fin_cases i <;> simp [three] <;> omega) _).mono
        rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
    have hq' : Projection.lower E q ∈ P :=
      show q ∈ Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
    apply hh.contains ((Motion.controlled h₁ h₂ hm).deriv hcost) (t:=1) (by decide) (by omega)
    intro z hz
    exact (Motion.controlled h₁ h₂ hm).samples z hz _ (thick_one.mpr (hh.sites z hz _ hq'))
  have hy : basis.d ≤ r.x := by omega
  apply h.transverse hh.prime hG hu he ((h.ordinary d).check_list _ basis ι u hy hn) ht (by omega) _ hf
  have hn' : r.x*r.x+2*r.x-basis.d*basis.d ≤ 36798*36798+2*36798 :=
    (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul hx' hx') (Nat.mul_le_mul_left _ hx'))
  have hmax := Nat.mul_le_mul hn' hs
  omega

end Graph
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : ListRate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

theorem ListJetData.assemble
    (h : ListJetData f ι u d j₀ T i₀ n) (hM : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (j₀ z))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hp : D.IsPrime) (ht : 1<T.card) (hs : ∀ z ∈ T,j₀ z ∈ MvPolynomial.zeroLocus E D)
    (htan : Tangent (M.differential d) D)
    (hsep : M.differential d M.D-M.D*M.R ∈ D)
    (hcheck : M.check_list d b ι u n r.x ∈ D) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), D = RingHom.ker φ ∧
      Nonempty (ListReconstruction φ b ι u M d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point D hp
  obtain ⟨z,hz,y,hy,he⟩ := Finset.one_lt_card.mp ht
  have hD : φ M.D ≠ 0 := by
    intro h'
    exact (hreg z hz).unit (by rw [←MvPolynomial.aeval_eq_eval];exact hs z hz _ h')
  rw [RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hsep
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh htan hD hsep
  have hm : ∀ a, φ (MvPolynomial.X M.value) ≠ baseMap φ a := by
    rw [hM]
    intro a ha
    have hx : MvPolynomial.X 0-MvPolynomial.C a ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr ha
    have h' (x : K) (hx' : x ∈ T) : j₀ x 0 = a := by
      have hl := hs _ hx' _ hx
      rwa [MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
        sub_eq_zero] at hl
    exact he (h.values hz hy ((h' z hz).trans (h' y hy).symm))
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨a,ha,ha',q,hq,hq'⟩ := hδ.pair_list (b:=b) h.constant h.unit
    h.char h.fresh hm (by omega : b.d < r.x) hn (RingHom.mem_ker.mp hcheck)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,a,ha,ha',q,hq,hq'⟩⟩⟩

theorem graph_load_list (hb : PhysicalBase k d ι n)
    (g : ListReconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
    (h : ListJetData f ι (ν Polynomial.X) d j₀ T 2 n)
    (hreg : ∀ z ∈ T,(G.motion d).Regular d (j₀ z))
    (hr : r.Valid b.d) (hx : G.Bounded s v₀) (hv : v₀ ≤ 4)
    (hB : B₀.S = four s) (hV : B₀.T = three v₀) (ha : 2*s ≤ B₀.a) (hb' : 2*v₀ ≤ B₀.b)
    (hG : G.eqn ∈ RingHom.ker φ) (hG' : ListShortEq k G.law)
    (hs : ∀ z ∈ T,j₀ z ∈ MvPolynomial.zeroLocus E (RingHom.ker φ))
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ RingHom.ker φ →
      G.eqn ∈ I → (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1)
    (hm : dim (RingHom.ker φ) = m+1) (h₂ : m=1 ∨ m=2)
    {c : ℚ} (hc : 95000/2*(64000/2:ℚ)^m ≤ c) :
    Cap (load (RingHom.ker φ) T j₀ (fun _ => 1)) (m+1)
      (c*coeff (B₀.chart E) (RingHom.ker φ) (m+1)) := by
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hseen : ∀ z ∈ T,Sees φ (G.motion d) g.deriv (j₀ z) :=
    fun z hz => Graph.sees g.orbit hG (hs z hz) (hreg z hz).unit
  have hn := hb.length
  have hx' := hr.bounds.2.2.1
  have hg := g.covered (lifted E) hbase h rfl hreg hseen hs hx' (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp := RingHom.ker_isPrime φ
  have hl : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hv' := hx.pos
  have ht := hx.wide
  have hw (i : Coord) (hi : i ≠ 0) : 1 ≤ three v₀ i := by
    fin_cases i
    · contradiction
    · exact le_rfl
    · exact (by decide : 1 ≤ 2)
    · exact hv'
  have hk := g.graph_rank hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
    (hx.index d) hw hx.pos hG hG' hcut hm (e:=3/2*L) (by change L<3/2*L;linarith)
    (a:=(3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m / ((m+1:ℕ):ℚ))
    (by rw [mul_div_cancel₀ _ (by positivity)])
  apply hg.mass hp hm (by omega) _ hk
  · refine graph_load_aux hx.pos hv hl h₂ ?_ hc
    refine Box.grow_coeff (by split <;> decide) ?_ ?_ hm
    · intro i
      apply le_trans _ ha
      rw [hB]
      exact Nat.mul_le_mul (by split <;> decide) (by fin_cases i <;> simp [four] <;> omega)
    · intro i
      apply le_trans _ hb'
      rw [hV]
      fin_cases i <;> simp [three] <;> split_ifs <;> omega
  intro z hz
  have hsep : MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 G.eqn) ≠ 0 := by
    rw [G.pd_eqn]; exact (hreg z hz).unit
  rcases h₂ with rfl | rfl
  · exact regular_two hp hm (hs z hz) hG hsep
  exact ⟨0,regular_three (hs z hz) hG hsep⟩

end Aster71
end
end

section

noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : ListRate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Graph
open MvPolynomial

def singlePrice (r : ListRate) (m : ℕ) := ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^m

theorem price_ge_list (hr : r.Valid b.d) (m : ℕ) : 95000/2*(64000/2:ℚ)^m ≤ singlePrice r m := by
  have hc : (95000:ℚ) ≤ r.c := by exact_mod_cast hr.bounds.2.2.2.1
  have hg : (64000:ℚ) ≤ r.graph := by exact_mod_cast hr.bounds.2.2.2.2.2.2.1
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    (by positivity) (by positivity)

theorem one_le_price_list (hr : r.Valid b.d) (m : ℕ) : 1 ≤ singlePrice r m :=
  le_trans (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by norm_num))) (price_ge_list hr m)

structure ListBoard (k : Type) [Field k] [Algebra (Polynomial k) E]
    {f : ListFamily} (b : f.Basis) (ι : K →+* E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (T : Finset K) (n : ℕ) (r : ListRate) (G : Graph E)
    (B : Box Coord) (s v : ℕ) (R : MvPolynomial Coord E) : Prop where
  physical : PhysicalBase k d ι n
  jet : ListJetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
  rate : r.Valid b.d
  bounds : G.Bounded s v
  deg : s ≤ 18
  index : v ≤ 4
  horiz : B.S = four s
  vert : B.T = three v
  left : 2*s ≤ B.a
  right : 2*v ≤ B.b
  regular : ∀ z ∈ T,(G.motion d).Regular d (j z)
  sites : ∀ z ∈ T,j z ∈ zeroLocus E (Ideal.span {R})
  prime : G.Component R
  short : ListShortEq k G.law

namespace ListBoard
variable (h : ListBoard k b ι d j₀ T n r G B₀ s v₀ R)
include h

theorem first : (G.motion d).Small B₀.S s := by rw [h.horiz];exact h.bounds.ordinary d
theorem second : (G.motion d).Small B₀.T v₀ := by rw [h.vert];exact h.bounds.index d
theorem length : 2*r.x ≤ n := by
  have hn := h.physical.length
  have hx := h.rate.bounds.2.2.1
  omega

theorem curve :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 1 ((r.c+1:ℚ)/2) := by
  have hJ := h.jet
  have H := (G.motion d).onCurve_list h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
    hJ.inside hJ.inj (by decide : 0<2) h.first h.second h.left h.right
  have hh := h.rate.bounds
  have ht := h.physical.length
  have hv : Set.InjOn (fun z => eval (j₀ z) ((G.motion d).flow d 0)) (T : Set K) :=
    by simpa only [Motion.flow,eval_X,motion] using hJ.values
  have hr := H.all (I:=Ideal.span {R}) h.rate (by omega) (by omega) hv
  refine hr.mono ?_
  push_cast
  linarith

theorem singular {U : Finset K} (hu : U ⊆ T)
    (hD : Ideal.span {R} ≤ D) (hp : D.IsPrime) (hd : dim D = m+1)
    (hh : m=1 ∨ m=2) (ht : 1 < U.card)
    (hs : ∀ z ∈ U,j₀ z ∈ zeroLocus E D)
    (htan : Tangent ((G.motion d).differential d) D)
    (hch : (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∈ D)
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ D →
      G.eqn ∈ I → (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1) :
    Cap (load D U j₀ (fun _ => 1)) (m+1) (singlePrice r m*coeff (B₀.chart E) D (m+1)) := by
  have hG := hD (Ideal.mem_span_singleton.mpr h.prime.factor)
  have hJ := h.jet.sub hu (le_refl 2)
  have hr (z : K) (hz : z ∈ U) := h.regular z (hu hz)
  have hv : (G.motion d).differential d (G.motion d).D-
      (G.motion d).D*(G.motion d).R ∈ D := by
    rw [G.diff_denom,sub_right_comm,sub_self,zero_sub]
    exact D.neg_mem hG
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := hJ.assemble (M:=G.motion d) rfl hr h.rate h.length hp ht hs htan hv hch
  exact graph_load_list h.physical g hJ hr h.rate h.bounds h.index h.horiz h.vert h.left h.right
    hG h.short hs hcut hd hh (price_ge_list h.rate m)

theorem surface [CharP E 2130706433]
    (hf : (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R}) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (singlePrice r 1) := by
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hs (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  by_cases ht : U.card ≤ 1
  · exact load_unit hd (le_trans (by exact_mod_cast ht) (one_le_price_list h.rate 1))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<U.card by omega)
  have hA : G.A ∉ D := by
    intro hA
    have he := hs z hz _ hA
    rw [aeval_eq_eval] at he
    exact (h.regular z (hu hz)).unit he
  have hG := hD (Ideal.mem_span_singleton.mpr h.prime.factor)
  by_contra hh
  have hb : Heavy B₀ D U j₀ s v₀ 2 ((r.c+1:ℚ)/2) r.graph := by
    refine ⟨hp,hd,hs,by decide,h.left,h.right,by positivity,(h.curve.restrict hD).sub hu,?_⟩
    simpa [singlePrice,U] using hh
  obtain ⟨htan,hch⟩ := h.bounds.test_list h.horiz h.vert h.deg (p:=2130706433) (by decide)
    hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz => h.regular z (hu hz)) hG hA
    ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
  apply hh
  apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
  intro I hi hi' hg hF
  exact prime_second h.prime.prime (h.prime.minimal I hi (fun e => hA (hi' e)) hg) hf hF

end ListBoard
end Graph
end Aster71
end
end

section
namespace Aster71.Graph

theorem price_max_list {d : ℕ} {r : ListRate} (hr : r.Valid d) :
    ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^2 ≤ 518600000000000/8 := by
  have hh : (r.c+1:ℚ)*r.graph*r.graph ≤ 518600000000000 := by
    exact_mod_cast hr.charges.2.2.2.1
  linarith only [hh]

end Aster71.Graph
end

section

noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : ListRate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Graph
open MvPolynomial

namespace ListBoard
variable (h : ListBoard k b ι d j₀ T n r G B₀ s v₀ R)
include h

theorem dim_eq : dim (Ideal.span {R}) = 3 := by
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
    (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hd
  exact Nat.succ.inj hd

theorem volume [CharP E 2130706433] :
    Cap (load (Ideal.span {R}) T j₀ (fun _ => 1)) 3
      (singlePrice r 2 * coeff (B₀.chart E) (Ideal.span {R}) 3) := by
  have hp := Ideal.isPrime_span_singleton_of_prime h.prime.prime
  by_cases ht : T.card ≤ 1
  · exact load_unit h.dim_eq (le_trans (by exact_mod_cast ht) (one_le_price_list h.rate 2))
  by_cases hf : (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∈ Ideal.span {R}
  · apply h.singular (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
      (by omega) h.sites (h.prime.fixed d) hf
    intro I hi _ he _
    have hh : G.eqn ≠ 0 := by
      intro hh
      apply h.prime.unit
      rw [←G.pd_eqn,hh,map_zero];exact Ideal.zero_mem _
    exact prime_first hi hh he
  have hh := h.surface hf
  obtain ⟨hd,hx,_⟩ := h.rate.bounds
  have h' : b.d ≤ r.x := hd.trans (le_trans (by decide) hx)
  have hfee : Tariff B₀ s v₀ ((G.motion d).check_list d b ι (ν Polynomial.X) n r.x) (r.wt b.d) :=
    ⟨h.first.check_list _ _ _ _ h' h.length,h.second.check_list _ _ _ _ h' h.length⟩
  have hw : 18266 < r.x := by omega
  have hc := h.rate.charges.2.1
  generalize hδ : (18266:ℕ) = δ₁ at hw hc
  have hcheck := h.jet.check_list h.regular rfl b hδ hw.le h.length
  have hs : singlePrice r 1 * ((r.wt b.d:ℚ)/2) ≤ ↑(r.x-δ₁:ℕ)*singlePrice r 2 := by
    have h₀ : singlePrice r 2 = singlePrice r 1 * ((r.graph:ℚ)/2) := by unfold singlePrice;ring
    rw [h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
    apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_price_list h.rate 1))
    rw [←mul_div_assoc,←Nat.cast_mul]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw [mul_comm];omega))
      (by norm_num)
  exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (one_le_price_list h.rate 1)) (by decide)
    le_rfl hp h.dim_eq hf (hfee.allowed (by decide : 0<2) h.left h.right)
    (fun z hz => Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs

theorem count [CharP E 2130706433] :
    (T.card:ℚ) ≤ 518600000000000/8 * coeff (B₀.chart E) (Ideal.span {R}) 3 * 6 := by
  apply le_trans (cap_points (d:=3) (by simp) h.sites h.volume)
  rw [show Nat.factorial 3 = 6 by decide,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (price_max_list h.rate) (coeff_nonneg h.dim_eq.le)) (by norm_num)

end ListBoard
end Graph
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : ListRate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Graph
open MvPolynomial

open Census

theorem regular_count_list [CharP E 2130706433]
    (hp : PhysicalBase k d ι n)
    (hj : ListJetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hb : G.Bounded s v₀) (hs : s ≤ 18) (hv : v₀ ≤ 4)
    (he : ∀ z ∈ T,eval (j₀ z) G.law = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) G.A ≠ 0)
    (hshort : ListShortEq k G.law)
    (h₁ : firstCost s v₀ ≤ e)
    (h₂ : G.a ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e) :
    (T.card:ℚ) ≤ 518600000000000*e := by
  rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
  · have h₀ : (v₀:ℚ) ≤ s := by exact_mod_cast hb.wide
    have hn : 0 ≤ e := le_trans (by
      unfold firstCost
      linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
        (show (0:ℚ) ≤ (v₀:ℚ)^3 by positivity)]) h₁
    rw [ht,card_empty,Nat.cast_zero]
    positivity
  have hd : ∀ y ∈ T,eval (G.point (j₀ y)) G.A ≠ 0 := by
    intro y hy
    rw [G.keep G.lower];exact ha y hy
  obtain ⟨R,hR⟩ := component (G.eval_eqn (he _ hz)) (hd _ hz)
  let B₀ := graphBox s v₀ hb.pos hb.wide
  have hh : Doubled B₀ s v₀ := ⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
  have hc : ListBoard k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R :=
    ⟨hp,G.jet_list hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
      fun y hy => G.regular (hj.aligned _ hy) (he _ hy) (ha _ hy),
      fun y hy => hR.sites (G.eval_eqn (he _ hy)) (hd _ hy),hR,hshort⟩
  have hl : coeff (B₀.chart E) (Ideal.span {R}) 3 * 6 / 8 ≤ e := by
    by_cases hx : G.a = 0
    · exact (hh.first_cost hR hx).trans h₁
    exact (hh.second_cost hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
  linarith only [hc.count,hl]

end Graph
end Aster71
end
end
end UnitScalarJointRows
