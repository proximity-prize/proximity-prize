import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization
import ProximityPrize.SubmissionLower.FS16FastScalar24
set_option Elab.async false

/- Scalar023 -/
set_option linter.all false
section
set_option Elab.async false
set_option linter.all false
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open FS16Aster71

section

noncomputable section
namespace FS16Scalar7109.Factors
open FS16Aster71.Factors
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

theorem mapped_degree (ι : E →+* L) (H : MvPolynomial Coord E) :
    (MvPolynomial.map ι H).totalDegree = H.totalDegree := by
  rw [totalDegree,totalDegree,support_map_of_injective _ ι.injective]

theorem mapped_index (ι : E →+* L) (H : MvPolynomial Coord E) :
    idx (MvPolynomial.map ι H) = idx H := by
  unfold idx weightedTotalDegree
  rw [support_map_of_injective _ ι.injective]

theorem paired (h : TypeCap H b u) (hp : TypeCap P n m)
    (hd : P ∣ ρ H) (hn : ¬Prime (ρ H)) :
    2*n ≤ b ∧ 2*m ≤ u ∧
      ∃ Q : MvPolynomial Coord L,TypeCap Q n m ∧ Q ∣ ρ H ∧ ¬P ∣ Q := by
  obtain ⟨g,hg⟩ := moved h.prime hp.prime hd hn
  have hq : Prime (twist g P) := (MulEquiv.prime_iff _).mpr hp.prime
  have ht : TypeCap (twist g P) n m := ⟨hq,
    (mapped_degree g.toRingEquiv.toRingHom P).trans hp.degree,
    (mapped_index g.toRingEquiv.toRingHom P).trans hp.index⟩
  have h₀ := Covers.base hd g
  have hc := hp.prime.irreducible.isRelPrime_iff_not_dvd.mpr hg
  have hr := hc.mul_dvd hd h₀
  obtain ⟨W,hw⟩ := hr
  have hl := (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    h.prime.ne_zero
  have hw' : W ≠ 0 := right_ne_zero_of_mul (hw ▸ hl)
  have hp' := mul_ne_zero hp.prime.ne_zero hq.ne_zero
  have h₁ := (mapped_degree (algebraMap E L) H).trans h.degree
  have h₂ := (mapped_index (algebraMap E L) H).trans h.index
  rw [hw,totalDegree_mul_of_isDomain hp' hw',
    totalDegree_mul_of_isDomain hp.prime.ne_zero hq.ne_zero,hp.degree,ht.degree] at h₁
  rw [hw,idx,weight_mul _ hp' hw',weight_mul _ hp.prime.ne_zero hq.ne_zero,
    ←idx,←idx,hp.index,ht.index] at h₂
  exact ⟨by omega,by omega,_,ht,h₀,hg⟩

theorem first_factor (h : TypeCap H b u) :
    ∃ P : MvPolynomial Coord L,Prime P ∧ P ∣ ρ H := by
  have hn := (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    h.prime.ne_zero
  have hu : ¬IsUnit (ρ H) := by
    intro hu
    exact h.degree_pos.ne' <| ((mapped_degree (algebraMap E L) H).trans h.degree).symm.trans
      (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  obtain ⟨Q,hQ,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hn
  exact ⟨Q,UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ,hd⟩

end FS16Scalar7109.Factors
end
end

section

noncomputable section
namespace FS16Scalar7109.Factors
open FS16Aster71.Factors
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open FS16Aster71.Layers
open Koala73.Protocol Layers

variable {f : Family} {y : K → Coord → E} {T : Finset K}
  {ι : K →+* E} {w : E} {d : Derivation ℤ E E}

def extended (L : Type) [Field L] [Algebra E L] (y : K → Coord → E) :=
  fun z => extPoint L (y z)

variable (L) in
theorem extend_jets (h : JetData f ι w d y T 3 n) :
    ∃ D : Derivation ℤ L L,JetData f ((algebraMap E L).comp ι)
      (algebraMap E L w) D (extended L y) T 3 n := by
  have := Algebra.FormallyEtale.of_isSeparable E L
  obtain ⟨D,hD⟩ := Koala73.Polar.prolong L d
  let j := algebraMap E L
  refine ⟨D,fun c => ?_,?_,fun i hi => ?_,fun a => ?_,h.inside,?_,fun z hz => ?_,
    fun z hz i hi => ?_⟩
  · rw [RingHom.comp_apply,hD,h.constant,map_zero]
  · rw [hD,h.unit,map_one]
  · simpa only [map_add,map_natCast,map_one] using
      ((map_ne_zero_iff j j.injective).mpr (h.char i hi))
  · simpa only [nodeAt,RingHom.comp_apply,map_sub] using
      ((map_ne_zero_iff j j.injective).mpr (h.fresh a))
  · intro x hx z hz he
    exact h.values hx hz (j.injective he)
  · change algebraMap E L (y z 0) = _
    rw [h.init z hz,translate,translate,←Polynomial.coeff_map,Polynomial.map_taylor,
      Polynomial.map_map]
  change D (algebraMap E L (y z i)) = algebraMap E L (y z _)
  rw [hD,h.aligned z hz i hi]

end FS16Scalar7109.Factors
end
end

section

noncomputable section
namespace FS16Scalar7109.Factors
open FS16Aster71.Factors
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open FS16Aster71.Layers hiding Supply
open Koala73.Protocol Layers Module

variable {f : Family} {y : K → Coord → E} {T : Finset K}
  {V : Submodule E (MvPolynomial Coord E)} {j w : ℕ}

theorem map_around (x : Coord → E) (H : MvPolynomial Coord E) :
    around (extPoint L x) (ρ H) = ρ (around x H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [around]
  | add H F ih ih' => rw [map_add,map_add,ih,ih',map_add,map_add]
  | mul_X H i ih => rw [map_mul,map_mul,ih,map_mul,map_mul];simp [around,extPoint]

theorem map_contact (h : H ∈ thick x j) : ρ H ∈ thick (extPoint L x) j := by
  refine in_thick.mpr fun i hi => ?_
  rw [map_around,coeff_map,in_thick.mp h i hi,map_zero]

def liftSpace (L : Type) [Field L] [Algebra E L] (V : Submodule E (MvPolynomial Coord E)) :=
  Submodule.span L (MvPolynomial.map (algebraMap E L) '' (V : Set (MvPolynomial Coord E)))

theorem lift_stage (h : Stage T y b w j V) :
    Stage T (extended L y) b w j (liftSpace L V) := by
  refine ⟨Submodule.span_le.mpr ?_,fun F hF z hz => ?_⟩
  · rintro _ ⟨G,hG,rfl⟩
    exact Extension.frame _ (h.cap hG)
  have he : liftSpace L V ≤ (thick (extended L y z) j).restrictScalars L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨G,hG,rfl⟩
    exact map_contact (h.contact _ hG z hz)
  exact he hF

theorem full_rank (V : Submodule E (MvPolynomial Coord E)) :
    Box.imageDim ⊥ V = finrank E V := by
  apply (Submodule.equivMapOfInjective _ _ _).finrank_eq.symm
  intro x y h
  exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_sub (Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial Coord E))) _ _).trans
      (sub_eq_zero.mpr h))))

theorem lift_rank (L : Type) [Field L] [Algebra E L] (h : Stage T y b w j V) :
    finrank E V ≤ finrank L (liftSpace L V) := by
  let _ := Submodule.finiteDimensional_of_le h.cap
  let _ := Submodule.finiteDimensional_of_le (lift_stage (L:=L) h).cap
  rw [←full_rank,←full_rank]
  exact Extension.rank bot_le (fun F hF => Submodule.subset_span ⟨_,hF,rfl⟩)

def long_lift (L : Type) [Field L] [Algebra E L] {σ : ℚ} (h : FS16Scalar7109.Layers.Supply T y b w n (fun _ _ => True) σ) :
    FS16Scalar7109.Layers.Supply T (extended L y) b w n (fun _ _ => True) σ where
  spaces j := liftSpace L (h.spaces j)
  proper j hj := lift_stage (h.proper j hj)
  rows _ _ := fun F _ => Submodule.subset_span (show True from trivial)
  lower := h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj =>
    lift_rank L (h.proper j (mem_range.mp hj))))

theorem setup_lift (L : Type) [Field L] [Algebra E L] [IsGalois E L] (g : FS16Scalar7109.Layers.Setup f y) :
    Nonempty (FS16Scalar7109.Layers.Setup f (extended L y)) := by
  obtain ⟨D,hD⟩ := extend_jets L g.jets
  exact ⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩

end FS16Scalar7109.Factors
end
end

section

noncomputable section
namespace FS16Scalar7109.Factors
open FS16Aster71.Factors
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open FS16Aster71.Layers hiding Supply
open Extension Layers Koala73.Protocol
variable {c : L} {ℓ : L →ₗ[E] E}
  {I : Ideal (MvPolynomial Coord E)} {r t z w j : ℕ}
  {y : K → Coord → E} {T : Finset K}

theorem project_C (ℓ : L →ₗ[E] E) (c : L) :
    project ℓ (MvPolynomial.C c) = MvPolynomial.C (ℓ c) := by
  ext a
  rw [project_coeff,coeff_C,coeff_C]
  split_ifs <;> simp

theorem project_shift (ℓ : L →ₗ[E] E) (x : Coord → E) (F : MvPolynomial Coord L) :
    project ℓ (around (extPoint L x) F) = around x (project ℓ F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [around,project_C]
  | add F G ih ih' => rw [map_add,map_add,ih,ih',map_add,map_add]
  | mul_X F i ih =>
    have he : MvPolynomial.X i = ρ (MvPolynomial.X i) := (map_X ..).symm
    rw [map_mul,he,project_mul,map_mul (around x),map_around,project_mul,ih]

theorem project_contact (h : F ∈ thick (extPoint L x) j) :
    project ℓ F ∈ thick x j := by
  refine in_thick.mpr fun i hi => ?_
  rw [←project_shift,project_coeff,in_thick.mp h i hi,map_zero]

theorem support_project (ℓ : L →ₗ[E] E) (F : MvPolynomial Coord L) :
    (project ℓ F).support ⊆ F.support := by
  intro i hi
  rw [mem_support_iff,project_coeff] at hi
  exact mem_support_iff.mpr (fun h => hi (by rw [h,map_zero]))

theorem projected (h : ∀ ℓ : L →ₗ[E] E,project ℓ F ∈ I) : F ∈ I.map ρ := by
  induction F using WellFounded.induction (measure (fun g : MvPolynomial Coord L =>
    g.support.card)).wf with
  | h F ih =>
    by_cases hF : F = 0
    · rw [hF];exact Ideal.zero_mem _
    obtain ⟨a,ha⟩ := support_nonempty.mpr hF
    obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one E (mem_support_iff.mp ha)
    let U := F.coeff a • ρ (project ℓ F)
    have hu : U ∈ I.map ρ :=
      ((I.map ρ).restrictScalars L).smul_mem (F.coeff a) (Ideal.mem_map_of_mem _ (h ℓ))
    have hs : (F-U).support ⊂ F.support := by
      constructor
      · intro i hi
        by_contra hn
        apply mem_support_iff.mp hi
        unfold U
        rw [coeff_sub,coeff_smul,coeff_map,project_coeff,
          notMem_support_iff.mp hn]
        simp
      intro he
      apply mem_support_iff.mp (he ha)
      unfold U
      rw [coeff_sub,coeff_smul,coeff_map,project_coeff,hℓ,map_one,smul_eq_mul,mul_one,sub_self]
    have hh : F-U ∈ I.map ρ := by
      refine ih _ (Finset.card_lt_card hs) ?_
      intro d
      unfold U
      rw [map_sub,project_smul]
      exact I.sub_mem (h d) ((I.restrictScalars E).smul_mem _ (h ℓ))
    exact (sub_add_cancel F U) ▸ (I.map ρ).add_mem hh hu

theorem lift_prior [IsGalois E L] (h : Prior D T y b w r t z) :
    Prior (ρ D) T (extended L y) b w r t z := by
  have hn := (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr h.ne
  refine ⟨hn,h.degree.trans_eq (mapped_degree _ _).symm,h.index.trans_eq
    (mapped_index _ _).symm,fun {j F} hF hc => ?_⟩
  rw [←map_pow,←Ideal.mem_span_singleton,←Set.image_singleton,←Ideal.map_span]
  apply projected
  intro ℓ
  apply Ideal.mem_span_singleton.mpr
  obtain ⟨h₁,h₂⟩ := flat.mem_frame.mp hF
  exact h.divides (flat.mem_frame.mpr
    ⟨h₁.via (support_project ℓ F),h₂.via (support_project ℓ F)⟩)
    (fun x hx => project_contact (hc x hx))

end FS16Scalar7109.Factors
end
end

section

noncomputable section
namespace FS16Scalar7109.Factors
open FS16Aster71.Factors
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open FS16Aster71.Layers hiding Supply
open Layers Koala73.Protocol
variable [Infinite E] [Infinite L] [IsSepClosed L] [CharP L 2130706433] [CharP E 2130706433]
  {f : Family} {y : K → Coord → E} {T : Finset K}

theorem active (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H)
    (hx : pderiv 3 H ≠ 0) : 3 ∈ P.vars := by
  have hm : pderiv 3 (ρ H) ≠ 0 := by
    rw [pderiv_map]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hx
  by_contra hn
  have hv := pderiv_eq_zero_of_notMem_vars hn
  apply partial_out hm
  apply Ideal.mem_span_singleton.mpr
  apply all_conjugates hH hp hd
  intro g
  obtain ⟨R,hr⟩ := Covers.base hd g
  have he : pderiv 3 (twist g P) = 0 := by
    rw [twist,mapEquiv_apply,pderiv_map,hv,map_zero]
  rw [hr,pderiv_mul,he,zero_mul,zero_add]
  exact dvd_mul_right ..

theorem accessible (hp : Prime P) (hd : pderiv 3 P ≠ 0) :
    Accessible (Ideal.span {P}) := by
  obtain ⟨x,hx⟩ := Projection.simple_point hp hd
  refine ⟨Ideal.isPrime_span_singleton_of_prime hp,⟨P,hp.ne_zero,rfl⟩,L,
    inferInstance,inferInstance,x,?_⟩
  rw [Ideal.map_span,Set.image_singleton]
  have he : MvPolynomial.map (algebraMap L L) P = P := by
    ext a
    rw [coeff_map]
    rfl
  rw [he]
  exact hx

theorem full (h : FS16Scalar7109.Layers.Full f y H b u T) (hp : TypeCap P n m) (hd : P ∣ ρ H)
    (hl : 2*n ≤ b) :
    FS16Scalar7109.Layers.Full f (extended L y) P n m T := by
  have h₀ := h.small
  exact ⟨⟨hp,h.inside,h.nonempty,fun x hx => through h.prime hp.prime hd (h.vanishes x hx)⟩,
    active h.prime hp.prime hd h.derivative,by omega⟩

theorem two_cost (h : FS16Scalar7109.Layers.Full f y H b u T) (g : FS16Scalar7109.Layers.Setup f y)
    (hp : TypeCap P n m) (hd : P ∣ ρ H)
    (hl : 2*n ≤ b) (hq : TypeCap Q n m) (hq' : Q ∣ ρ H) (he : ¬P ∣ Q) :
    (T.card:ℚ) ≤ FS16Scalar7109.Layers.discard n m := by
  obtain ⟨g'⟩ := setup_lift L g
  exact (full h hp hd hl).intersection g' (flat_mem.mpr ⟨hq.degree.le,hq.index.le⟩) he
    (fun z hz => through h.prime hq.prime hq' (h.vanishes z hz))

end FS16Scalar7109.Factors
end
end

section

noncomputable section
namespace FS16Scalar7109.Layers
open FS16Aster71.Layers hiding Supply
open FS16Aster71.Census
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

open FS16Aster71.Factors
open Factors

structure Trial where
  c : ℕ
  r : ℕ
  t : ℕ
  z : ℕ
  limits : List ℕ
deriving DecidableEq

namespace Trial
variable {W : Trial}

def price (W : Trial) (u : ℕ) := W.c*u*100000000000
def limit (W : Trial) (u : ℕ) := W.limits[u-3]?.getD 0
def width (W : Trial) (_u : ℕ) (_hit : Bool) := 97-W.r
def spanV (_W : Trial) (u : ℕ) (hit : Bool) :=
  if hit then 2*(u-2)+1 else 2*u-1

def Conditions (W : Trial) (b u : ℕ) :=
  3 ≤ u ∧ u ≤ 3*b ∧ b+W.r ≤ 97 ∧ u+W.t ≤ 39

structure Checked (W : Trial) : Prop where
  rate : 0 < W.c
  project : ∀ u : ℕ,0 < u → u+W.t ≤ 39 →
    ∀ hit : Bool, W.spanV u hit < 2*(W.width u hit-1) ∧
    FS16Scalar7109.Census.projectedCost (W.width u hit) u (↑(2*(W.width u hit-1):ℕ)) (W.spanV u hit) hit < W.price u
  localPrice : ∀ b u, W.Conditions b u → W.limit u < b →
    Afford b u W.r W.t W.z (W.price u)
  foreign : ∀ b u,3 ≤ u → u ≤ 3*b → 2*b+W.r ≤ 97 → 2*u+W.t ≤ 39 →
    discard b u < W.price (2*u) ∨ Plain b u W.r W.t W.z (W.price (2*u))

theorem price_mono (W : Trial) (hu : u ≤ v) : W.price u ≤ W.price v :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)

theorem price_add (W : Trial) (u v : ℕ) : W.price (u+v) = W.price u + W.price v := by
  unfold price
  ring

theorem Checked.positive (h : Checked W) (hu : 0 < u) : 0 < W.price u := by
  have := h.rate
  unfold price
  positivity

theorem Checked.full (h : Checked W) (g : Concrete k f y)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hh : Incidence f y H b u T) (hu : 0 < u)
    (hb : b+W.r ≤ 97) (hw : u+W.t ≤ 39) (hx : W.price u ≤ T.card)
    :
    Full f y H b u T := by
  refine ⟨hh,?_,by omega⟩
  by_contra hn
  let hit := decide ((2 : Coord) ∈ H.vars)
  have hb' : b ≤ W.width u hit := by unfold width; omega
  have hmiss : hit=false → 2 ∉ H.vars := fun e => of_decide_eq_false e
  obtain ⟨h₁,h₂⟩ := h.project u hu hw hit
  refine h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected (hit:=hit) g hF hm hu hn hmiss
    hb' (by unfold width;omega) h₁ ?_))
  intro i _ ha hi
  unfold spanV
  split
  · rename_i e
    have hl := ha 2 (of_decide_eq_true e)
    have h2 : 2 ≤ i.val := hl
    omega
  omega

end Trial
end FS16Scalar7109.Layers
end
end

section

noncomputable section
namespace FS16Scalar7109.Layers
open FS16Aster71.Layers hiding Supply
open FS16Aster71.Census
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

open FS16Aster71.Factors
open Factors
namespace Trial.Checked
variable {W : Trial}
  {L : Type} [Field L] [Algebra E L] [IsGalois E L] [IsSepClosed L]
  [CharP L 2130706433] [Infinite L]

local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

theorem descent (h : W.Checked) (g : Setup f y) (hh : Full f y H b u T)
    (hp : Prior D f.labels y 148213 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hb : b+W.r ≤ 97) (hw : u+W.t ≤ 39) (hx : W.price u ≤ T.card) :
    Prime (ρ H) := by
  by_contra hn
  obtain ⟨P,hP,hp'⟩ := FS16Scalar7109.Factors.first_factor (L:=L) hh.toTypeCap
  have ht : TypeCap P P.totalDegree (idx P) := ⟨hP,rfl,rfl⟩
  obtain ⟨hb',hu',Q,hQ,hq,hq'⟩ := FS16Scalar7109.Factors.paired hh.toTypeCap ht hp' hn
  have hg := Factors.full hh ht hp' hb'
  have hx' := (W.price_mono hu').trans hx
  rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) with he|he
  · exact he.not_ge ((Nat.cast_le.mpr hx').trans (FS16Scalar7109.Factors.two_cost hh g ht hp' hb' hQ hq hq'))
  obtain ⟨g'⟩ := FS16Scalar7109.Factors.setup_lift L g
  have hd' (x) (h₀ : x ∈ T) : eval (FS16Scalar7109.Factors.extended L y x) (ρ D) ≠ 0 := by
    rw [FS16Scalar7109.Factors.extended,eval_base]
    exact (map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
  exact hx'.not_gt (hg.plain g' (FS16Scalar7109.Factors.lift_prior hp) hd'
    (FS16Scalar7109.Factors.accessible hP hg.derivative) (h.positive (by have := hg.low;omega)) he)

theorem focus (h : W.Checked) (g : Concrete k f y) (hh : Incidence f y H b u T)
    (hp : Prior D f.labels y 148213 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hu : 0 < u) (hb : b+W.r ≤ 97) (hw : u+W.t ≤ 39)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hx : W.price u ≤ T.card)
    :
    Full f y H b u T ∧ Accessible (Ideal.span {H}) ∧ b ≤ W.limit u := by
  have hf := h.full g hF hm hh hu hb hw hx
  let L := SeparableClosure E
  let _ : Infinite L := Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
  let _ : CharP L 2130706433 := charP_of_injective_ringHom (algebraMap E L).injective _
  have hL := h.descent (L:=L) g.toSetup hf hp hd hb hw hx
  have ha := Accessible.of_map hh.prime hL hf.derivative
  refine ⟨hf,ha,le_of_not_gt fun hn => ?_⟩
  exact hx.not_gt (hf.afford g hp hd ha hF hm (h.positive hu)
    (h.localPrice _ _ ⟨hf.low,hh.index_le,hb,hw⟩ hn))

end Trial.Checked
end FS16Scalar7109.Layers
end
end

section

noncomputable section
namespace FS16Scalar7109.Raw
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

attribute [local instance] MvPolynomial.algebraMvPolynomial

abbrev den (k : Type) [Field k] :=
  (nonZeroDivisors (Polynomial k)).map (MvPolynomial.C (σ:=Coord))

theorem base_inj : Function.Injective toE :=
  MvPolynomial.map_injective _ (IsFractionRing.injective ..)

theorem base_ne (h : H ≠ 0) : toE H ≠ 0 := (map_ne_zero_iff _ base_inj).mpr h

theorem base_support (H : MvPolynomial Coord (Polynomial k)) :
    (toE H).support = H.support := support_map_of_injective _ (IsFractionRing.injective ..)

theorem base_degree (H : MvPolynomial Coord (Polynomial k)) :
    (toE H).totalDegree = H.totalDegree := by rw [totalDegree,totalDegree,base_support]

def index (H : MvPolynomial Coord (Polynomial k)) := weightedTotalDegree Fin.val H

theorem base_index (H : MvPolynomial Coord (Polynomial k)) :
    idx (toE H) = index H := by
  unfold idx index weightedTotalDegree
  rw [base_support]

theorem disjoint (h : 0 < H.totalDegree) :
    Disjoint (den k : Set (MvPolynomial Coord (Polynomial k))) (Ideal.span {H}) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ hh
  have hn : MvPolynomial.C p ≠ (0 : MvPolynomial Coord (Polynomial k)) :=
    (map_ne_zero_iff _ (C_injective _ _)).mpr (nonZeroDivisors.ne_zero hp)
  obtain ⟨F,hF⟩ := Ideal.mem_span_singleton.mp hh
  have h' : H*F ≠ 0 := hF ▸ hn
  have he := congrArg MvPolynomial.totalDegree hF
  rw [totalDegree_C,totalDegree_mul_of_isDomain
    (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')] at he
  omega

theorem local_prime (h : Prime H) (hd : 0 < H.totalDegree) : Prime (toE H) := by
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
    _ (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
  rw [Ideal.map_span,Set.image_singleton,algebraMap_def] at hp
  exact (Ideal.span_singleton_prime (base_ne h.ne_zero)).mp hp

theorem local_dvd (h : Prime H) (hd : 0 < H.totalDegree) :
    toE H ∣ toE F ↔ H ∣ F := by
  have hc := IsLocalization.under_map_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
    (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
  rw [Ideal.map_span,Set.image_singleton] at hc
  rw [←Ideal.mem_span_singleton,←Ideal.mem_span_singleton,←hc]
  rfl

end FS16Scalar7109.Raw
end
end
end

/- Scalar024 -/
set_option linter.all false
section
set_option Elab.async false
set_option linter.all false
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open FS16Aster71

section

noncomputable section
namespace FS16Scalar7109.Raw
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

def flip : MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k) :=
  eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i => Polynomial.C (MvPolynomial.X i))

theorem flip_C (p : Polynomial k) :
    flip (MvPolynomial.C p) = Polynomial.map MvPolynomial.C p :=
  eval₂Hom_C ..

theorem flip_X (i : Coord) :
    flip (MvPolynomial.X i : MvPolynomial Coord (Polynomial k)) =
      Polynomial.C (MvPolynomial.X i) :=
  by rw [flip,MvPolynomial.eval₂Hom_X']

theorem flip_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    ((flip F).coeff n).coeff a = (F.coeff a).coeff n := by
  induction F using MvPolynomial.induction_on generalizing a with
  | C p =>
    rw [flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add F G ih ih' =>
    rw [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ih,ih',MvPolynomial.coeff_add,Polynomial.coeff_add]
  | mul_X F i ih =>
    rw [map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
    split <;> simp [ih]

def wide : MvPolynomial Coord (Polynomial k) →+* MvPolynomial (Option Coord) k :=
  (optionEquivLeft k Coord).symm.toRingEquiv.toRingHom.comp flip

theorem wide_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    (wide F).coeff (a.optionElim n) = (F.coeff a).coeff n := by
  rw [←optionEquivLeft_coeff_coeff,←flip_coeff]
  change (((optionEquivLeft k Coord) ((optionEquivLeft k Coord).symm (flip F))).coeff n).coeff a = _
  rw [AlgEquiv.apply_symm_apply]

theorem wide_ne (h : F ≠ 0) : wide F ≠ 0 := by
  intro he
  apply h
  ext a n
  rw [←wide_coeff,he]
  simp

def weight (d : ℕ) (i : Option Coord) := i.elim 1 (fun _ => d)

theorem weight_eq (d n : ℕ) (a : Coord →₀ ℕ) :
    Finsupp.weight (weight d) (a.optionElim n) = n + d*a.degree := by
  rw [Finsupp.weight_eq_sum,Fintype.sum_option,Finsupp.degree_eq_weight_one,
    Finsupp.weight_eq_sum]
  simp only [weight,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some,
    Option.elim_none,Option.elim_some,smul_eq_mul,mul_one,mul_sum]
  exact congrArg (n+·) (sum_congr rfl (fun i _ => Nat.mul_comm ..))

end FS16Scalar7109.Raw
end
end

section

section

noncomputable section
namespace FS16Scalar7109.Raw
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

def altitude (d : ℕ) (F : MvPolynomial Coord (Polynomial k)) :=
  weightedTotalDegree (weight d) (wide F)

theorem altitude_iff :
    altitude d F ≤ m ↔ Height d m F := by
  rw [altitude,cap_equiv]
  constructor
  · intro h a ha
    have hp : F.coeff a ≠ 0 := mem_support_iff.mp ha
    have hi : a.optionElim (F.coeff a).natDegree ∈ (wide F).support := by
      rw [mem_support_iff,wide_coeff,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp
    simpa only [weight_eq] using h _ hi
  intro h a ha
  have hx := mem_support_iff.mp ha
  conv at hx => lhs;rw [←Finsupp.optionElim_some a,wide_coeff]
  have hn : F.coeff a.some ≠ 0 := by
    intro hz
    exact hx (by rw [hz,Polynomial.coeff_zero])
  have hn' := h _ (mem_support_iff.mpr hn)
  rw [←Finsupp.optionElim_some a,weight_eq]
  exact (Nat.add_le_add_right (Polynomial.le_natDegree_of_ne_zero hx) _).trans hn'

theorem ceiling (d : ℕ) (F : MvPolynomial Coord (Polynomial k)) :
    Height d (altitude d F) F :=
  altitude_iff.mp le_rfl

theorem altitude_mul (hF : F ≠ 0) (hG : G ≠ 0) (d : ℕ) :
    altitude d (F*G) = altitude d F + altitude d G := by
  unfold altitude
  rw [map_mul,weight_mul _ (wide_ne hF) (wide_ne hG)]

theorem altitude_mono (hd : d ≤ n) (F : MvPolynomial Coord (Polynomial k)) :
    altitude d F ≤ altitude n F := by
  apply altitude_iff.mpr
  intro i hi
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _).trans (ceiling n F i hi)

theorem altitude_degree (d : ℕ) (hF : F ≠ 0) :
    d*F.totalDegree ≤ altitude d F := by
  obtain ⟨i,hi,he⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hF)
    (fun x => x.sum fun _ a => a)
  rw [totalDegree,he]
  have h₀ := ceiling d F i hi
  exact (Nat.le_add_left _ _).trans h₀

theorem altitude_factors (d : ℕ) (hF : F ≠ 0) (hH : H ∣ F) :
    altitude d H ≤ altitude d F := by
  obtain ⟨G,rfl⟩ := hH
  rw [altitude_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF)]
  exact Nat.le_add_right ..

end FS16Scalar7109.Raw
end
end

section

noncomputable section
namespace FS16Scalar7109.Raw
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open FS16Aster71.Layers (Prior)
open FS16Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

theorem index_mul (hf : F ≠ 0) (hg : G ≠ 0) : index (F*G) = index F+index G := by
  let L := FractionRing (Polynomial k)
  rw [←base_index (E:=L),map_mul,idx,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (base_index F) (base_index G)

theorem index_le_degree (F : MvPolynomial Coord (Polynomial k)) :
    index F ≤ 3*F.totalDegree := by
  let L := FractionRing (Polynomial k)
  rw [←base_index (E:=L),←base_degree (E:=L) F]
  exact idx_le _

theorem degree_factor (hr : R ≠ 0) (h : H ∣ R) : H.totalDegree ≤ R.totalDegree := by
  obtain ⟨G,rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
  exact Nat.le_add_right ..

theorem index_factor (hr : R ≠ 0) (h : H ∣ R) : index H ≤ index R := by
  obtain ⟨G,rfl⟩ := h
  rw [index_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
  exact Nat.le_add_right ..

structure Seed (f : Family) (y : K → Coord → E)
    (R : MvPolynomial Coord (Polynomial k)) : Prop where
  ne : R ≠ 0
  degree : R.totalDegree ≤ 97
  order : index R ≤ 39
  height : altitude 131071 R < 72*178315
  vanishes : ∀ z ∈ f.labels,eval (y z) (toE R) = 0
  count : 10000000000000000 = f.labels.card

structure Atom (R H : MvPolynomial Coord (Polynomial k)) : Prop where
  prime : Prime H
  divides : H ∣ R
  positive : 0 < index H

namespace Atom
variable (h : Atom R H)
include h

theorem degree_pos : 0 < H.totalDegree := by
  have := index_le_degree H
  have := h.positive
  omega

theorem typeCap : TypeCap (toE H) H.totalDegree (index H) :=
  ⟨local_prime h.prime h.degree_pos,base_degree _,base_index _⟩

theorem short_height (hr : Seed f y R) : altitude 131071 H < 72*178315 :=
  (altitude_factors _ hr.ne h.divides).trans_lt hr.height

theorem box (hr : Seed f y R) : PolyBox k (72*178315) (toE H) :=
  polyBox_map (altitude_iff.mp (h.short_height hr).le)

theorem degree (hr : Seed f y R) : H.totalDegree ≤ 97 :=
  (degree_factor hr.ne h.divides).trans hr.degree

theorem bound (hr : Seed f y R) : index H ≤ 39 :=
  (index_factor hr.ne h.divides).trans hr.order

theorem short (hr : Seed f y R) : ShortEq k (toE H) :=
  (h.box hr).short (by decide) (((base_degree H).le.trans (h.degree hr)).trans (by decide))

theorem native : FS16Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩

end Atom
end FS16Scalar7109.Raw
end
end
end

namespace FS16Scalar7109.Contact
export FS16Aster71.Contact (
  Shape Form ord ord_eq deg_eq entries entry box
  mem_box box_mono full_box localX lineX lineX_ne lead unitJet
  contact tube tube_C tube_X transfer transfer_eq closed channel
  channel_ker loss shifted cost card_shifted Image project project_zero
  col selected selected_bound col_mem line_hom lead_hom raw_hom raw_mem
  inner_smul raw_succ raw_multiple shifted_multiple mono_eq mono_mem rangeAt upper
  upper_dim Tape pack pack_coeff pack_out pack_inj seriesSpace tape_dim
  series_dim series_mem physical columns physical_dim phys_mem phys_le physical_iff
  cut_dim pi_dim simultaneous accepts vault mem_vault vault_zero vault_bound
  pick loop loop_eq rows rows_eq Stable box_caps var_box
  const_box mul_box coeff_box dilation dilated dilation_stable ord_sum dilation_mono
  dilation_coeff delta recover var_down delta_stable recover_stable defect moves
  tick state state_add state_mul state_moves six_unit Scales scales_exist
  delta_recover recover_delta shear carries shear_dilation scaled_dvd line_coeff scaled_coeff
  clear_index drop_scaled cancel_line line_prime misses_line contact_clear contact_bound rest
  series_box series_zero normalized normal_box normal_dvd pair_unique Paired register
  register_apply paired_dim high_lower Balanced columnList project_smaller loss_inc liftColumn
  column_inj colForm colForm_add project_rows carry_eq lift_relation Precision precision_exists
  same_rank cut_by cut_domain shadow modTest shadow_le channel_zero modTest_zero
  shadow_dim modTest_bound partial_tube_var partial_tube partial_local partial_drop arc arc_eq
  perturb perturb_moves perturb_pass solve_step undo_arc point arc_map arrange
  inverse TiltBound state_deg perturb_height perturb_total packet_dvd packet_zero perturb_zero
  order_of_perturb order_at read_degree partial_height read_field read_zero read_order roots_bound
  sum_shortfall sum_adjust regular_sum multiple multiple_dim factor_physical quotient_pick congruent
  limitAt read_congruent regular_vanish Meter Gain)
end FS16Scalar7109.Contact

namespace FS16Scalar7109.Biv
export FS16Aster71.Biv (
  stack rows_eq_stack to_sheet cost_series asNat asNat_eq costFast cost_fast
  prefix_le sheet_transfer sizeBox degBox derBox poleBox size_sheet deg_sheet
  der_sheet deg_tally choose_tally pole_tally massFast degFast derFast poleFast
  mass_fast deg_fast der_fast pole_fast linear_lower linear_exact linear_fast)
end FS16Scalar7109.Biv

namespace FS16Scalar7109.Biv
theorem primary_cost : Contact.cost 7619 3284 3284 5645 = 9319634408498572 := by
  rewrite [cost_fast (by decide)]
  decide +kernel

theorem reserve_cost : Contact.cost 148213 63000 63000 110383 = 25301482121723087055195 := by
  rewrite [cost_fast (by decide)]
  decide +kernel

end FS16Scalar7109.Biv

section

noncomputable section
namespace FS16Scalar7109.Raw
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open FS16Aster71.Layers (Prior)
open FS16Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def locus (y : K → Coord → E) (T : Finset K) (F : MvPolynomial Coord (Polynomial k)) :=
  T.filter fun z => eval (y z) (toE F) = 0

theorem locus_mul (y : K → Coord → E) (T : Finset K)
    (F G : MvPolynomial Coord (Polynomial k)) :
    locus y T (F*G) = locus y T F ∪ locus y T G := by
  ext z
  simp only [locus,mem_filter,mem_union,map_mul,mul_eq_zero,and_or_left]

theorem locus_unit (hu : IsUnit F) (y : K → Coord → E) (T : Finset K) :
    locus y T F = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  exact ((hu.map toE).map (eval (y z))).ne_zero (mem_filter.mp hz).2

theorem locus_zero (h : Prime H) (hu : index H = 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K)) :
    (locus y T H).card ≤ H.totalDegree := by
  rcases Nat.eq_zero_or_pos H.totalDegree with hz|hb
  · have he := totalDegree_eq_zero_iff_eq_C.mp hz
    have hx : H.coeff 0 ≠ 0 := by
      intro hn
      exact h.ne_zero (by rw [he,hn,map_zero])
    have hq : (ν (H.coeff 0)) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr hx
    have hm : locus y T H = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have ht := (mem_filter.mp hz).2
      rw [he,map_C,eval_C] at ht
      exact hq ht
    simp [hm]
  have ht : TypeCap (toE H) H.totalDegree (index H) :=
    ⟨local_prime h hb,base_degree _,base_index _⟩
  exact ht.single hu (hj.mono (show locus y T H ⊆ T from filter_subset _ _))
    (fun z hz => (mem_filter.mp hz).2)

theorem spread (W : Trial) (hr : R ≠ 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (h : ∀ H, Atom R H → (locus y T H).card ≤ W.price (index H)) :
    (locus y T R).card ≤ R.totalDegree + W.price (index R) := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hr rfl)
  | h₂ F hF => simp [locus_unit hF]
  | h₃ F H hF hp ih =>
    have h₀ : (locus y T H).card ≤ H.totalDegree + W.price (index H) := by
      rcases Nat.eq_zero_or_pos (index H) with he|he
      · exact (locus_zero hp he hj).trans (Nat.le_add_right ..)
      exact (h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
    have h₁ := ih hF (fun G hG =>
      h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
    rw [locus_mul,totalDegree_mul_of_isDomain hp.ne_zero hF,
      index_mul hp.ne_zero hF,W.price_add]
    exact (card_union_le ..).trans (by omega)

end FS16Scalar7109.Raw
end
end

section

noncomputable section
namespace FS16Scalar7109.Raw
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open FS16Aster71.Layers (Prior)
open FS16Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def rest (f : Family) (y : K → Coord → E) (D : MvPolynomial Coord (Polynomial k)) :=
  f.labels.filter fun x => eval (y x) (toE D) ≠ 0

def sites (f : Family) (y : K → Coord → E) (D H : MvPolynomial Coord (Polynomial k)) :=
  locus y (rest f y D) H

def hits (f : Family) (y : K → Coord → E) (H : MvPolynomial Coord (Polynomial k)) :=
  locus y f.labels H

theorem site_mem {z : K} :
    z ∈ sites f y D H ↔ (z ∈ f.labels ∧ eval (y z) (toE D) ≠ 0) ∧
      eval (y z) (toE H) = 0 := by
  simp only [sites,locus,rest,mem_filter]

theorem sites_subset (f : Family) (y : K → Coord → E)
    (D H : MvPolynomial Coord (Polynomial k)) :
    sites f y D H ⊆ hits f y H := by
  intro z hz
  obtain ⟨⟨hz,_⟩,hz'⟩ := site_mem.mp hz
  exact mem_filter.mpr ⟨hz,hz'⟩

theorem sites_one (f : Family) (y : K → Coord → E) (H : MvPolynomial Coord (Polynomial k)) :
    sites f y 1 H = hits f y H := by
  simp [sites,rest,hits]

theorem sum_rest (f : Family) (y : K → Coord → E) (D : MvPolynomial Coord (Polynomial k)) :
    (hits f y D).card + (rest f y D).card = f.labels.card :=
  (card_filter_add_card_filter_not (fun z => eval (y z) (toE D) = 0))

structure Reserve (f : Family) (y : K → Coord → E)
    (R D : MvPolynomial Coord (Polynomial k)) (W : Trial) : Prop where
  divides : D ∣ R
  prior : Prior (toE D) f.labels y 148213 63000 W.r W.t W.z

structure Excess (f : Family) (y : K → Coord → E)
    (R D H : MvPolynomial Coord (Polynomial k)) (W : Trial) : Prop extends Atom R H where
  joint : D*H ∣ R
  large : W.price (index H) < (sites f y D H).card

theorem Seed.search (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : 97 + W.price (39-index D) < (rest f y D).card) :
    ∃ H, Excess f y R D H W := by
  obtain ⟨F,rfl⟩ := hd
  have hn := h.ne
  have ht := right_ne_zero_of_mul hn
  have hx : locus y (rest f y D) F = rest f y D := by
    refine filter_true_of_mem fun z hz => ?_
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    have he := h.vanishes z hz
    rw [map_mul,map_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  have hb := (degree_factor hn (dvd_mul_left F D)).trans h.degree
  have hi := h.order
  rw [index_mul (left_ne_zero_of_mul hn) ht] at hi
  have hu := W.price_mono (show index F ≤ 39-index D by omega)
  by_contra! hh
  have ht' : ∀ H,Atom F H → (locus y (rest f y D) H).card ≤ W.price (index H) := by
    intro H hH
    apply le_of_not_gt
    intro he
    exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
      mul_dvd_mul_left _ hH.divides,he⟩
  have hm := spread (T:=rest f y D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
  rw [hx] at hm
  exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))

end FS16Scalar7109.Raw
end
end

section

noncomputable section
namespace FS16Scalar7109.Raw
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open FS16Aster71.Layers (Prior)
open FS16Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def Offset (b u n z : ℕ) :=
  slice b u 148213 63000 < ((z:ℚ)+1)*((n:ℚ)-discard b u)

structure Rich (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    (n : ℕ) : Prop extends Atom R H where
  full : Full f y (toE H) H.totalDegree (index H) (hits f y H)
  large : n < (hits f y H).card

namespace Excess
variable (h : Excess f y R D H W)
include h

theorem incidence :
    Incidence f y (toE H) H.totalDegree (index H) (sites f y D H) :=
  ⟨h.typeCap,fun _ hx => (site_mem.mp hx).1.1,
    card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h.large),fun _ hx => (site_mem.mp hx).2⟩

theorem coprime : IsRelPrime (toE D) (toE H) :=
  h.incidence.coprime (fun _ hx => (site_mem.mp hx).1.2)

theorem focus (g : Concrete k f y) (hr : Seed f y R) (hw : W.Checked)
    (hd : Reserve f y R D W) :
    Rich f y R H (W.price (index H)) ∧ H.totalDegree ≤ W.limit (index H) := by
  have hx := (degree_factor hr.ne h.joint).trans hr.degree
  have ht := (index_factor hr.ne h.joint).trans hr.order
  have hn := ne_zero_of_dvd_ne_zero hr.ne hd.divides
  rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
  rw [index_mul hn h.prime.ne_zero] at ht
  have hb := hd.prior.degree
  have hu := hd.prior.index
  rw [base_degree] at hb
  rw [base_index] at hu
  obtain ⟨hf,_,hl⟩ := hw.focus g h.incidence hd.prior
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by omega) (by omega)
    (h.toAtom.box hr) (by decide) h.large.le
  have he := sites_subset f y D H
  exact ⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
    fun _ hz => (mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
    h.large.trans_le (card_le_card he)⟩,hl⟩

end Excess

namespace Rich
variable (h : Rich f y R H n)
include h

theorem prior (g : Setup f y) {z : ℕ} (ho : Offset H.totalDegree (index H) n z) :
    Prior (toE H) f.labels y 148213 63000 H.totalDegree (index H) z := by
  apply h.full.prior g
  exact lt_of_lt_of_le ho (mul_le_mul_of_nonneg_left
    (sub_le_sub (Nat.cast_le.mpr h.large.le) le_rfl) (by positivity))

theorem reserve (g : Setup f y) (hb : W.r ≤ H.totalDegree) (hu : W.t ≤ index H)
    (ho : Offset H.totalDegree (index H) n W.z) : Reserve f y R H W :=
  ⟨h.divides,(h.prior g ho).narrow le_rfl le_rfl hb hu le_rfl⟩

end Rich
end FS16Scalar7109.Raw
end
end

section

noncomputable section
namespace FS16Scalar7109.Raw
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open FS16Aster71.Layers (Prior)
open FS16Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def target : ℕ := 10000000000000000

theorem Seed.retry (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : (hits f y D).card + 97 + W.price (39-index D) < target) :
    ∃ H, Excess f y R D H W := by
  apply h.search g hd
  have he := sum_rest f y D
  rw [← h.count] at he
  unfold target at hl
  omega

theorem Reserve.one (f : Family) (y : K → Coord → E)
    (R : MvPolynomial Coord (Polynomial k)) (h₁ : W.r = 0) (h₂ : W.t = 0) :
    Reserve f y R 1 W := by
  refine ⟨one_dvd _,?_⟩
  rw [map_one,h₁,h₂]
  exact Prior.none ..

theorem Excess.reserve {V : Trial}
    (h : Excess f y R D H W)
    (g : Setup f y) (hD : Rich f y R D n) (hH : Rich f y R H m)
    (hb : V.r ≤ D.totalDegree + H.totalDegree) (hu : V.t ≤ index D + index H)
    (ho : Offset D.totalDegree (index D) n V.z)
    (he : Offset H.totalDegree (index H) m V.z) :
    Reserve f y R (D*H) V := by
  refine ⟨h.joint,?_⟩
  rw [map_mul]
  exact ((hD.prior g ho).two (hH.prior g he) h.coprime).narrow le_rfl le_rfl hb hu le_rfl

theorem Seed.retry_two {V : Trial}
    (hr : Seed f y R) (g : Setup f y)
    (h : Excess f y R D H W) (hD : Rich f y R D n)
    (hl : (hits f y D).card ≤ i) (hh : (hits f y H).card ≤ j)
    (he : i+j+97+V.price (39-index D-index H) < target) :
    ∃ G,Excess f y R (D*H) G V := by
  apply hr.retry g h.joint
  rw [hits,locus_mul,index_mul hD.prime.ne_zero h.prime.ne_zero,←Nat.sub_sub]
  have hb := (card_union_le (hits f y D) (hits f y H)).trans (Nat.add_le_add hl hh)
  unfold hits at hb
  omega

end FS16Scalar7109.Raw
end
end
end

/- Scalar029 -/
set_option linter.all false
section
set_option Elab.async false
set_option linter.all false
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
open FS16Aster71

section

noncomputable section
namespace FS16Scalar7109.Raw
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open FS16Aster71.Layers (Prior)
open FS16Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def graphSpeed (b u : ℕ) := max (b-1) (u-2)

structure GraphStop (b u n : ℕ) (both : Bool) : Prop where
  low : 3 ≤ u
  high : u ≤ 5
  degree : b ≤ 18
  main : 521100000000000*firstCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u ≤ n
  mixed : both = true → u=5 →
     521100000000000*secondCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u ≤ n

def mixedLead (L : Type) [Field L] [Algebra (Polynomial k) L]
    (H : MvPolynomial Coord (Polynomial k)) :=
  pderiv 2 (pderiv 3 (MvPolynomial.map (algebraMap (Polynomial k) L) H)) ≠ 0

namespace Rich
variable (h : Rich f y R H m)
include h

theorem graph {both : Bool} (g : Concrete k f y) (hr : Seed f y R)
    (hx : GraphStop H.totalDegree (index H) n both)
    (hb : mixedLead E H → both = true) : (hits f y H).card ≤ n := by
  let u := index H
  let b := H.totalDegree
  let A := ((n:ℚ)-discard b u)/521100000000000
  have hu : 3 ≤ u := hx.low
  have hu' : u ≤ 5 := hx.high
  have h₀ : b ≤ 18 := hx.degree
  have h₁ : firstCost (graphSpeed b u) (↑(u-2:ℕ)) ≤ A := by
    unfold A b u
    linarith only [hx.main]
  have h₂ (hd : pderiv 2 (pderiv 3 (toE H)) ≠ 0) (hv : 3 ≤ u-2) :
      secondCost (graphSpeed b u) (↑(u-2:ℕ)) ≤ A := by
    unfold A b u
    linarith only [hx.mixed (hb hd) (show u=5 by omega)]
  have ht := h.full.graph_count g (h.toAtom.short hr)
    (show u=u-2+2 by omega) (show graphSpeed b u ≤ 17 by unfold graphSpeed;omega)
    (by omega) (by omega) (by change b ≤ _;unfold graphSpeed;omega) (le_max_right ..) h₁ h₂
  apply Nat.cast_le (α:=ℚ) |>.mp
  exact ht.trans_eq (by unfold A b u;ring)

theorem reject (g : Concrete k f y) (hr : Seed f y R)
    (hx : GraphStop H.totalDegree (index H) m true) : False :=
  h.large.not_ge (h.graph g hr hx (fun _ => rfl))

end Rich
end FS16Scalar7109.Raw
end
end

section

noncomputable section
namespace FS16Scalar7109.Raw
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open FS16Aster71.Layers (Prior)
open FS16Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def primary : Trial := ⟨2564,0,0,0,[16,13,7]⟩

def possible (W : Trial) (b u : ℕ) :=
  3 ≤ u ∧ u ≤ 39 ∧ u ≤ 3*b ∧ b ≤ W.limit u

theorem Rich.possible (h : Rich f y R H n) (hr : Seed f y R)
    (hw : H.totalDegree ≤ W.limit (index H)) :
    possible W H.totalDegree (index H) :=
  ⟨h.full.low,h.toAtom.bound hr,index_le_degree _,hw⟩

def Favored (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k)) :=
  index H ≤ 4 → ∀ G,Atom R G → 5 ≤ index G →
    (hits f y G).card ≤ primary.price (index G)

structure Leader (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    : Prop extends Rich f y R H (primary.price (index H)) where
  cap : possible primary H.totalDegree (index H)
  choice : Favored f y R H

theorem Seed.initial (hr : Seed f y R) (g : Setup f y) :
    ∃ H,Excess f y R 1 H primary := by
  apply hr.retry g (one_dvd _)
  have he : hits f y (1 : MvPolynomial Coord (Polynomial k)) = ∅ :=
    locus_unit isUnit_one _ _
  rw [he,card_empty]
  exact lt_of_le_of_lt (Nat.add_le_add_left
    (primary.price_mono (Nat.sub_le 39 _)) _) (by decide)

theorem Seed.select (hr : Seed f y R) (g : Concrete k f y) (hp : primary.Checked) :
    ∃ H,Leader f y R H := by
  have hh : ∃ H,Excess f y R 1 H primary ∧ Favored f y R H := by
    by_cases hn : ∃ H,Excess f y R 1 H primary ∧ 5 ≤ index H
    · obtain ⟨H,h₁,h₂⟩ := hn
      exact ⟨H,h₁,fun h => False.elim (by omega)⟩
    obtain ⟨H,hH⟩ := hr.initial g.toSetup
    refine ⟨H,hH,fun _ G hG hg => le_of_not_gt fun he => ?_⟩
    exact hn ⟨G,⟨hG,by simpa using hG.divides,by rwa [sites_one]⟩,hg⟩
  obtain ⟨H,hH,hc⟩ := hh
  obtain ⟨h₁,h₂⟩ := hH.focus g hr hp (Reserve.one _ _ _ rfl rfl)
  exact ⟨H,h₁,h₁.possible hr h₂,hc⟩

end FS16Scalar7109.Raw
end
end

section

noncomputable section
namespace FS16Scalar7109.Raw
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open FS16Aster71.Layers (Prior)
open FS16Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

variable {V : Trial} {e v j₀ : ℕ}

structure Pair (W V : Trial) (b u n e v : ℕ) : Prop where
  degree : V.r ≤ b+e
  order : V.t ≤ u+v
  first : Offset b u (primary.price u) V.z
  second : Offset e v (W.price v) V.z
  fee : ∃ m : ℕ,n+m+97+V.price (39-u-v) < target ∧
    (GraphStop e v m true ∨ u ≤ 4 ∧ 5 ≤ v ∧ primary.price v ≤ m)

structure Cascade (W V : Trial) (b u n : ℕ) : Prop where
  degree : W.r ≤ b
  order : W.t ≤ u
  initial : Offset b u (primary.price u) W.z
  need : n+97+W.price (39-u) < target
  candidates : ∀ e v,possible W e v → GraphStop e v (W.price v) true ∨ Pair W V b u n e v
  last : ∀ e v,possible V e v → GraphStop e v (V.price v) true

namespace Leader
variable (h : Leader f y R H) (hr : Seed f y R)
include h hr

theorem second_fee (g : Concrete k f y)
    (hg : Rich f y R G (W.price (index G)))
    (hp : Pair W V H.totalDegree (index H) n G.totalDegree (index G)) :
    ∃ m : ℕ,(hits f y G).card ≤ m ∧
      n+m+97+V.price (39-index H-index G) < target := by
  obtain ⟨m,hm,hg'⟩ := hp.fee
  refine ⟨m,?_,hm⟩
  rcases hg' with he|⟨hu,hv,he⟩
  · exact hg.graph g hr he (fun _ => rfl)
  exact (h.choice hu G hg.toAtom hv).trans he

theorem accumulate (g : Concrete k f y) (hw : W.Checked) (hv : V.Checked)
    (hc : Cascade W V H.totalDegree (index H) n) : Rich f y R H n := by
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  have hd := h.toRich.reserve g.toSetup hc.degree hc.order hc.initial
  obtain ⟨G,hG⟩ := hr.retry g.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 97) _) hc.need)
  obtain ⟨hg,hg'⟩ := hG.focus g hr hw hd
  rcases hc.candidates _ _ (hg.possible hr hg') with he|hp
  · exact hg.reject g hr he
  obtain ⟨m,hm,hl⟩ := h.second_fee hr g hg hp
  have hd' := hG.reserve g.toSetup h.toRich hg hp.degree hp.order hp.first hp.second
  obtain ⟨Q,hQ⟩ := hr.retry_two g.toSetup hG h.toRich hn hm hl
  obtain ⟨hq,hq'⟩ := hQ.focus g hr hv hd'
  exact hq.reject g hr (hc.last _ _ (hq.possible hr hq'))

end Leader
end FS16Scalar7109.Raw
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def hv (b u s : ℕ) :=
  let v := vRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def mv (b u s a w : ℕ) :=
  let v := vRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)

def fee (b u a w : ℕ) := 117532^2*mv b u (originRate b u) a w

theorem hv_eq (hs : 33*vRate u ≤ s) (b : ℕ) : (hv b u s:ℚ) = costH b u s := by
  have he : 220*u*vRate u ≤ 120*b*vRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*vRate u),Nat.zero_le (b*vRate u)]
  unfold hv costH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem mv_eq (hs : 33*vRate u ≤ s) (b a w : ℕ) :
    (mv b u s a w:ℚ) = costM b u s a w := by
  have he : 220*u*w*vRate u ≤ 20*vRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*vRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*vRate u)]
  unfold mv costM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem fee_eq (b u a w : ℕ) : (fee b u a w:ℚ) = 720*slice b u a w := by
  rw [fee,Nat.cast_mul,mv_eq (show 33*vRate u ≤ originRate b u from le_max_left ..),Layers.slice]
  push_cast
  ring

def Below (b u a w n : ℕ) := fee b u a w < 720*n
def Ahead (b u n z : ℕ) :=
  fee b u 148213 63000 + (z+1)*fee b u b u < (z+1)*720*n

instance : Decidable (Below b u a w n) := by unfold Below;infer_instance
instance : Decidable (Ahead b u n z) := by unfold Ahead;infer_instance

theorem Below.sound (h : Below b u a w n) : slice b u a w < n := by
  have he : (fee b u a w:ℚ) < 720*n := by exact_mod_cast (show fee b u a w < 720*n from h)
  rw [fee_eq] at he
  linarith only [he]

theorem Ahead.sound (h : Ahead b u n z) : Offset b u n z := by
  have he : (fee b u 148213 63000:ℚ)+((z:ℚ)+1)*fee b u b u < ((z:ℚ)+1)*720*n := by
    unfold Ahead at h
    exact_mod_cast h
  rw [fee_eq,fee_eq] at he
  unfold Offset Layers.discard
  linarith only [he]

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def graphI (b u n : ℕ) (both : Bool) :=
  let s := graphSpeed b u
  let v := u-2
  3 ≤ u ∧ u ≤ 5 ∧ b ≤ 18 ∧
  521100000000000*180*(6*s*v^2)+fee b u b u ≤
    720*n + 521100000000000*180*(3*v^3) ∧
  (both = true → u = 5 →
    521100000000000*180*(4*s*v^2+(2*v-1)*(4*s*v))+fee b u b u ≤
      720*n + 521100000000000*180*((2*v-1)*(3*v^2)))

instance {both : Bool} : Decidable (graphI b u n both) := by
  unfold graphI
  dsimp only
  infer_instance

theorem graph_cleared {p q : ℕ}
    (h : 521100000000000*180*p+fee b u b u ≤ 720*n+521100000000000*180*q) :
    521100000000000*(((p:ℚ)-q)/4)+Layers.discard b u ≤ n := by
  have he : (521100000000000:ℚ)*180*p+fee b u b u ≤ 720*n+521100000000000*180*q := by
    exact_mod_cast h
  rw [fee_eq] at he
  unfold Layers.discard
  linarith only [he]

theorem graph_sound {both : Bool} (h : graphI b u n both) :
    GraphStop b u n both := by
  obtain ⟨hu,hv,hb,h₁,h₂⟩ := h
  refine ⟨hu,hv,hb,?_,fun he hs => ?_⟩
  · have ht := graph_cleared h₁
    push_cast at ht
    exact ht
  have ht := graph_cleared (h₂ he hs)
  push_cast at ht
  rw [Nat.cast_sub (by omega : 1 ≤ 2*(u-2))] at ht
  push_cast at ht
  unfold secondCost
  linarith only [ht]

def projectedI (b u s v n : ℕ) (hit : Bool) :=
  let w := if hit then (3:ℕ) else 2
  stripFee s v*((6*u+6*w*b)*v+12*u*w*s)*v <
    36*n + stripFee s v*(11*u*w*v)*v

instance {hit : Bool} : Decidable (projectedI b u s v n hit) := by
  unfold projectedI
  dsimp only
  infer_instance

theorem projected_sound {hit : Bool} (h : projectedI b u s v n hit) :
    FS16Scalar7109.Census.projectedCost b u s v hit < n := by
  let w := if hit then (3:ℕ) else 2
  have ht : (stripFee s v:ℚ)*((6*u+6*w*b)*v+12*u*w*s)*v <
      36*n+stripFee s v*(11*u*w*v)*v := by
    unfold projectedI at h
    dsimp only at h
    exact_mod_cast h
  unfold FS16Scalar7109.Census.projectedCost
  dsimp only
  unfold w at ht
  linarith only [ht]

end FS16Scalar7109.Tests
end
end

open FS16Aster71

section

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def check (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && check p n

theorem checked {p : ℕ → Bool} (h : check p n = true) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
    · exact h.1
    exact ih h.2 he

def limits (W : Trial) (p : ℕ → ℕ → Bool) :=
  check (fun i =>
    let u := i+3
    check (fun j => if u ≤ 3*(j+1) then p (j+1) u else true) (W.limit u)) 37

theorem limits_sound {p : ℕ → ℕ → Bool} (h : limits W p = true)
    (ha : possible W b u) : p b u = true := by
  obtain ⟨hu,hv,ht,hb⟩ := ha
  obtain ⟨i,rfl⟩ : ∃ i,u = i+3 := ⟨u-3,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,b = j+1 := ⟨b-1,by omega⟩
  have hh := checked h (show i < 37 by omega)
  have he := checked hh (show j < W.limit (i+3) from hb)
  exact (ite_eq_left ht).symm.trans he

def checkProjection (W : Trial) :=
  check (fun i =>
    let u := i+1
    [false,true].all (fun hit =>
      let s := 2*(W.width u hit-1)
      let v := W.spanV u hit
      decide (v < s ∧ projectedI (W.width u hit) u s v (W.price u) hit))) (39-W.t)

theorem projection_sound (h : checkProjection W = true)
    (hu : 0 < u) (hv : u+W.t ≤ 39) :
    ∀ hit : Bool, W.spanV u hit < 2*(W.width u hit-1) ∧
    FS16Scalar7109.Census.projectedCost (W.width u hit) u (↑(2*(W.width u hit-1):ℕ)) (W.spanV u hit) hit < W.price u := by
  obtain ⟨i,rfl⟩ : ∃ i,u=i+1 := ⟨u-1,by omega⟩
  have hh := checked h (show i < 39-W.t by omega)
  intro hit
  dsimp only at hh
  have ha := List.all_eq_true.mp hh hit (by cases hit <;> simp)
  exact ⟨(of_decide_eq_true ha).1,projected_sound (of_decide_eq_true ha).2⟩

def pairI (W V : Trial) (b u n a v : ℕ) :=
  let burden := n+97+V.price (39-u-v)
  let m := target-burden-1
  V.r ≤ b+a ∧ V.t ≤ u+v ∧ Ahead b u (primary.price u) V.z ∧
    Ahead a v (W.price v) V.z ∧ burden < target ∧
    (graphI a v m true ∨ u ≤ 4 ∧ 5 ≤ v ∧ primary.price v ≤ m)

instance : Decidable (pairI W V b u n a v) := by
  unfold pairI
  dsimp only
  infer_instance

theorem pair_sound (h : pairI W V b u n a v) : Pair W V b u n a v := by
  obtain ⟨hb,ht,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨hb,ht,h₁.sound,h₂.sound,target-(n+97+V.price (39-u-v))-1,by omega,?_⟩
  exact h₄.imp_left graph_sound

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def backup : Trial := ⟨1583,2,3,23,[]⟩
def corner : Trial := ⟨931,8,3,22,[]⟩
def sixth : Trial := ⟨857,5,4,60,[]⟩
def medium : Trial := ⟨1070,4,4,28,[]⟩
def fifth : Trial := ⟨882,2,5,95,[]⟩
def thirdBand : Trial := ⟨833,11,3,37,[]⟩
def upperFourth : Trial := ⟨857,9,4,101,[]⟩
def trials := [primary,backup,corner,sixth,medium,fifth,thirdBand,upperFourth]
def Complete := ∀ W ∈ trials,W.Checked

def cascadeI (W V : Trial) (b u n : ℕ) :=
  W ∈ trials ∧ V ∈ trials ∧ W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    n+97+W.price (39-u) < target ∧
    limits W (fun e v => decide (graphI e v (W.price v) true ∨ pairI W V b u n e v)) = true ∧
    limits V (fun e v => decide (graphI e v (V.price v) true)) = true

instance : Decidable (cascadeI W V b u n) := by unfold cascadeI;infer_instance

theorem cascade_sound (h : cascadeI W V b u n) (hc : Complete) :
    W.Checked ∧ V.Checked ∧ Cascade W V b u n := by
  obtain ⟨hw,hv,hb,hu,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨hc W hw,hc V hv,hb,hu,h₁.sound,h₂,fun e v he => ?_,fun e v he => ?_⟩
  · exact (of_decide_eq_true (limits_sound h₃ he)).imp graph_sound pair_sound
  exact graph_sound (of_decide_eq_true (limits_sound h₄ he))

def reserveFor (b u : ℕ) :=
  if u = 3 ∧ 8 ≤ b then corner else if u = 4 ∧ b = 4 then medium else backup

def scalarCap (b u : ℕ) :=
  target-98-(reserveFor b u).price (39-u)

def doneI (b u : ℕ) :=
  (b=10 ∧ u=4) ∨ (b=11 ∧ u=4) ∨ (b=5 ∧ u=5) ∨ (b=6 ∧ u=5) ∨ (b=12 ∧ u=4) ∨ (b=7 ∧ u=5) ∨ (b=2 ∧ u=5) ∨ (b=3 ∧ u=5) ∨ (b=4 ∧ u=5) ∨ (b=11 ∧ u=3) ∨ (b=12 ∧ u=3) ∨ (b=13 ∧ u=3) ∨ (b=14 ∧ u=3) ∨ (b=15 ∧ u=3) ∨ (b=16 ∧ u=3) ∨ (b=13 ∧ u=4) ∨ (b=6 ∧ u=4) ∨ (b=7 ∧ u=4) ∨ (b=8 ∧ u=4) ∨ (b=9 ∧ u=4) ∨ (b=5 ∧ u=4) ∨ graphI b u (primary.price u) true ∨
    (cascadeI (reserveFor b u) backup b u (scalarCap b u) ∧ graphI b u (scalarCap b u) true)

instance : Decidable (doneI b u) := by unfold doneI;infer_instance

def finalI (b u : ℕ) : Bool := decide (doneI b u)

theorem allocation_table : limits primary finalI = true := by decide +kernel

theorem allocation_done (ha : possible primary b u) : doneI b u := by
  exact of_decide_eq_true (limits_sound allocation_table ha)

end FS16Scalar7109.Tests
end
end

section
noncomputable section
namespace FS16Scalar7109.Raw
open FS16Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open FS16Aster71.Layers (Prior)
open FS16Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests
theorem scalar_exclusion (hr : Seed f y R) (g : Concrete k f y) (hc : Complete)
    (grid10 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=10 → index H=4 → False)
    (grid : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=11 → index H=4 → False)
    (grid5 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=5 → index H=5 → False)
    (grid6 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=6 → index H=5 → False)
    (grid12 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=12 → index H=4 → False)
    (grid7 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=7 → index H=5 → False)
    (grid2 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=2 → index H=5 → False)
    (grid3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=3 → index H=5 → False)
    (grid4 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=4 → index H=5 → False)
    (grid11_3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=11 → index H=3 → False)
    (grid12_3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=12 → index H=3 → False)
    (grid13_3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=13 → index H=3 → False)
    (grid14_3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=14 → index H=3 → False)
    (grid15_3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=15 → index H=3 → False)
    (grid16_3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=16 → index H=3 → False)
    (grid13 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=13 → index H=4 → False)
    (grid6_4 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=6 → index H=4 → False)
    (grid7_4 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=7 → index H=4 → False)
    (grid8 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=8 → index H=4 → False)
    (grid9 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=9 → index H=4 → False)
    (grid5_4 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=5 → index H=4 → False) :
    False := by
  obtain ⟨H,h⟩ := hr.select g (hc primary (by decide))
  rcases allocation_done h.cap with ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | h₀ | ⟨h₁,h₂⟩
  · have test : cascadeI upperFourth backup 10 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade upperFourth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid10 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI upperFourth backup 11 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade upperFourth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI fifth backup 5 5 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade fifth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid5 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI fifth backup 6 5 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade fifth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid6 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI upperFourth backup 12 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade upperFourth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid12 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI fifth backup 7 5 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade fifth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid7 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI fifth backup 2 5 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade fifth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid2 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI fifth backup 3 5 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade fifth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI fifth backup 4 5 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade fifth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid4 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI thirdBand backup 11 3 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade thirdBand backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid11_3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI thirdBand backup 12 3 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade thirdBand backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid12_3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI thirdBand backup 13 3 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade thirdBand backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid13_3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI thirdBand backup 14 3 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade thirdBand backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid14_3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI thirdBand backup 15 3 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade thirdBand backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid15_3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI thirdBand backup 16 3 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade thirdBand backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid16_3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI upperFourth backup 13 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade upperFourth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid13 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI sixth backup 6 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade sixth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid6_4 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI sixth backup 7 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade sixth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid7_4 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI sixth backup 8 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade sixth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid8 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI upperFourth backup 9 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade upperFourth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid9 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI sixth backup 5 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade sixth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid5_4 H (h.accumulate hr g hw hv plan) hb hu
  · exact h.toRich.reject g hr (graph_sound h₀)
  obtain ⟨hw,hv,hh⟩ := cascade_sound h₁ hc
  have hrich := h.accumulate hr g hw hv hh
  exact hrich.reject g hr (graph_sound h₂)

end FS16Scalar7109.Raw
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

theorem complete_projection (ht : trials.all checkProjection = true) (hw : W ∈ trials) :
    ∀ u : ℕ, 0 < u → u+W.t ≤ 39 →
      ∀ hit : Bool, W.spanV u hit < 2*(W.width u hit-1) ∧
      FS16Scalar7109.Census.projectedCost (W.width u hit) u (↑(2*(W.width u hit-1):ℕ)) (W.spanV u hit) hit < W.price u :=
  fun _ hu hv => projection_sound (List.all_eq_true.mp ht W hw) hu hv

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def ramp (m s n : ℕ) :=
  let j := min n (m/s+1)
  (2*j*m-j*(j-1)*s)/2

theorem ramp_raw (m s n : ℕ) (h : ∀ i : ℕ,i<n → i*s ≤ m) :
    (2*n*m-n*(n-1)*s)/2 = ∑ i ∈ range n,(m-i*s) := by
  have he : (∑ i ∈ range n,(m-i*s))+(∑ i ∈ range n,i)*s=n*m := by
    rw [sum_mul,←sum_add_distrib]
    conv_rhs => rw [←card_range n,←smul_eq_mul,←sum_const]
    exact sum_congr rfl (fun i hi => Nat.sub_add_cancel (h i (mem_range.mp hi)))
  have hf := congrArg (fun z => z*s) (sum_range_id_mul_two n)
  have hg : 2*n*m = 2*(∑ i ∈ range n,(m-i*s))+n*(n-1)*s := by
    linarith only [he,hf]
  rw [hg,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem ramp_eq (hs : 0 < s) (m n : ℕ) :
    ramp m s n = ∑ i ∈ range n,(m-i*s) := by
  let j := min n (m/s+1)
  have he (i : ℕ) : i < j ↔ i<n ∧ i*s ≤ m := by
    rw [show j=min n (m/s+1) from rfl,lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hs]
  refine (ramp_raw m s j (fun i hi => ((he i).mp hi).2)).trans ?_
  refine sum_subset (range_mono (min_le_left ..)) fun i hi hn => ?_
  rw [mem_range] at hi hn
  rw [he] at hn
  omega

theorem cut_range (f : ℕ → ℕ) (hl : l ≤ m) (hm : m ≤ n) :
    ∑ i ∈ range n,f i = ((∑ i ∈ range l,f i)+(∑ i ∈ range (m-l),f (l+i)))+
      ∑ i ∈ range (n-m),f (m+i) := by
  rw [←sum_range_add,Nat.add_sub_of_le hl,←sum_range_add,Nat.add_sub_of_le hm]

end FS16Scalar7109.Contact
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

open Koala73.Geometry.FS16Halyard71

def rowCols (a d n b c r : ℕ) :=
  ramp (n-(b+c+r)*d) d (a+1-(b+c+r))

end FS16Scalar7109.Contact
end
end

end
end

/- Scalar030 -/
set_option linter.all false
section
set_option Elab.async false
set_option linter.all false
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
open FS16Aster71

section
noncomputable section
open FS16Aster71
namespace FS16Scalar7109.Contact.JointSeed
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Koala73.Geometry.FS16Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Above the base degrees retain a nonincreasing cap on the last three exponents.
At a fixed degree this is equivalent to reserving a minimum first exponent.
This condition is preserved under translations in the first variable. -/
def topCap (n : ℕ) :=
  if n ≤ 85 then 37 else if n ≤ 87 then 35 else if n ≤ 89 then 33 else if n ≤ 91 then 31 else if n ≤ 93 then 29 else if n ≤ 95 then 27 else 25

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  split_ifs <;> omega
def offset (n : ℕ) := if n ≤ 83 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 83 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 97 39 11).filter
  (fun x => x 2 + x 3 ≤ 17 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 97 ∧ ord x ≤ 39 ∧
    x 3 ≤ 11 ∧ x 2 + x 3 ≤ 17 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  FS16Aster71.Tickets.Joint.fee 39 11 17 (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
theorem keys_card (m : ℕ) : (keys m).card = bill m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α m) ≤ bill m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles) (hi : i < charge m x) (α : k) :
    col α m x i ∈ targets α m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 97) (hw : b+2*c+3*d ≤ 39)
    (hd : d ≤ 11) (hc : c+d ≤ 17) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

  let q := a+b+c+d
  let i := offset q
  have hi : i ≤ a := by
    unfold i offset q
    unfold headroom at htop
    split <;> omega
  let J := unitJet α
  let U := (targets α m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 39 → d ≤ 11 → c+d ≤ 17 →
      h < FS16Aster71.Tickets.Joint.fee 39 11 17 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 83 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 97 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 97 by omega,hw,hd,hc,he'⟩
      rw [charge,deg_eq]
      change h < FS16Aster71.Tickets.Joint.fee 39 11 17 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := FS16Aster71.Tickets.Joint.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 97) (hw : b+2*c+3*d ≤ 39)
    (hd : d ≤ 11) (hc : c+d ≤ 17) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 97) (hw : b+2*c+3*d ≤ 39)
    (hd : d ≤ 11) (hc : c+d ≤ 17) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 97) hw hd hc
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (top_anti (by omega))))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α m := by
  obtain ⟨ha,hw,hl,hc,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

variable {ι : Type} {pin msg : ι → k}
def availability (d n : ℕ) (x : Shape) :=
  n-d*x.degree

def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (availability d n)

def heightSum (d n : ℕ) := ∑ x ∈ tiles,availability d n x
instance collect_finite : Module.Finite k (collect k d n) := FS16Aster71.Contact.space_finite

theorem collect_physical : collect k d n ≤ physical k 97 39 11 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  refine ⟨(mem_filter.mp ha).1,?_⟩
  exact hb

theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

theorem estimate [Fintype ι] (pin msg : ι → k) (m d n : ℕ) :
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 97 39 11 d n ⊓ collect k d n : Submodule k (Form k)) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=(vault pin msg m 97 39 11 d n ⊓ collect k d n)) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => ⟨mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩,hG⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)

theorem pick_tile [Fintype ι] (pin msg : ι → k) (hh : Fintype.card ι * bill m < heightSum d n) :
    ∃ F ∈ (vault pin msg m 97 39 11 d n ⊓ collect k d n),F ≠ 0 := by
  by_contra! he
  have hz : (vault pin msg m 97 39 11 d n ⊓ collect k d n) = ⊥ :=
    eq_bot_iff.mpr fun F hF => (Submodule.mem_bot _).mpr (he F hF)
  have ht := estimate pin msg m d n
  rw [hz,finrank_bot,Nat.add_zero] at ht
  exact hh.not_ge ht

end FS16Scalar7109.Contact.JointSeed
end

end

section
noncomputable section
open FS16Aster71
namespace FS16Scalar7109.Contact.JointSeed
open Finset Koala73.Geometry.FS16Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

/-- The cap on c+d adds the segment of slope two to the original row. -/
def clippedRamp (m n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  ramp m 4 l + ramp (m-r-3*l) 3 (h-l) +
    ramp (m-(f+r)-2*h) 2 (j-h) + ramp (m-u-j) 1 (n-j)

theorem by_ranges (m n r f u : ℕ) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    ramp m 4 l + ramp (m-r-3*l) 3 (h-l) +
      ramp (m-(f+r)-2*h) 2 (j-h) + ramp (m-u-j) 1 (n-j) =
      ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    omega
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  omega

theorem clipped_eq (m n r f u : ℕ) (hr : r ≤ f) :
    clippedRamp m n r f u =
      ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact by_ranges m n r f u hr l h j hl hh hj el eh ej

def baseFee (m b c d : ℕ) :=
  let s := 39-(b+2*c+3*d)
  let f := 17-(c+d)
  let r := min (11-d) f
  let u := min (FS16Aster71.Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (84-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (84-(b+c+d)),FS16Aster71.Tickets.Joint.fee 39 11 17 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [FS16Aster71.Tickets.Joint.fee,FS16Aster71.Tickets.Joint.saved,FS16Aster71.Tickets.pairedGain,FS16Aster71.Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

end FS16Scalar7109.Contact.JointSeed
end
end

section
noncomputable section
open FS16Aster71
namespace FS16Scalar7109.Contact.JointSeed
open Finset Koala73.Geometry.FS16Halyard71 Koala73.Geometry Koala73.Pivot7101
open scoped Classical

abbrev ExtraFn := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
def chunk (extra : ExtraFn) (b c d n v l : ℕ) :=
  if b+c+d ≤ v then extra b c d n v l else 0

def clipped (base : ℕ → ℕ → ℕ → ℕ) (extra : ExtraFn) (b c d : ℕ) :=
  if c+d ≤ 17 then
    base b c d +
      chunk extra b c d 84 37 2 +
      chunk extra b c d 86 35 2 +
      chunk extra b c d 88 33 2 +
      chunk extra b c d 90 31 2 +
      chunk extra b c d 92 29 2 +
      chunk extra b c d 94 27 2 +
      chunk extra b c d 96 25 2
  else 0

def validSegment (n v l : ℕ) : Prop := v ≤ n ∧ 83 < n ∧ ∀ j<l, topCap (n+j) = v
def extendsRows (F : Shape → ℕ) (extra : ExtraFn) : Prop :=
  ∀ b c d n v l, validSegment n v l → b+c+d ≤ v →
    extra b c d n v l = ∑ j ∈ range l, F (vec (n-(b+c+d)+j) b c d)

theorem count_rows (F : Shape → ℕ) (base : ℕ → ℕ → ℕ → ℕ) (extra : ExtraFn)
    (hs : ∀ b c d, base b c d = ∑ i ∈ range (84-(b+c+d)),F (vec i b c d))
    (he : extendsRows F extra) :
    rows 39 11 (clipped base extra) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a; rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [h0,h1,h2,clipped]
  by_cases hc : c+d ≤ 17
  · simp only [hc,true_and,ite_true]
    have each (n v l : ℕ) (ok : validSegment n v l) :
        chunk extra b c d n v l =
          ∑ j ∈ range l, if headroom (n-(b+c+d)+j+b+c+d) (b+c+d)
            then F (vec (n-(b+c+d)+j) b c d) else 0 := by
      have hn := ok.2.1
      have cond (j : ℕ) (hj : j ∈ range l) :
          headroom (n-(b+c+d)+j+b+c+d) (b+c+d) ↔ b+c+d ≤ v := by
        rw [headroom,show n-(b+c+d)+j+b+c+d=n+j by omega,ok.2.2 j (mem_range.mp hj)]
        omega
      by_cases hv : b+c+d ≤ v
      · rw [chunk,ite_eq_left hv, he b c d n v l ok hv]
        refine sum_congr rfl fun j hj => ?_
        rw [ite_eq_left ((cond j hj).mpr hv)]
      rw [chunk,ite_eq_right hv]
      symm
      refine sum_eq_zero fun j hj => ?_
      rw [ite_eq_right (mt (cond j hj).mp hv)]
    rw [show 97+1-(b+c+d)=96-(b+c+d)+2 by omega,sum_range_add,
        show 96-(b+c+d)=94-(b+c+d)+2 by omega,sum_range_add,
        show 94-(b+c+d)=92-(b+c+d)+2 by omega,sum_range_add,
        show 92-(b+c+d)=90-(b+c+d)+2 by omega,sum_range_add,
        show 90-(b+c+d)=88-(b+c+d)+2 by omega,sum_range_add,
        show 88-(b+c+d)=86-(b+c+d)+2 by omega,sum_range_add,
        show 86-(b+c+d)=84-(b+c+d)+2 by omega,sum_range_add]
    refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [hs]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [ite_eq_left (show headroom (i+b+c+d) (b+c+d) from Or.inl (by omega))]
    · exact each 84 37 2 (by unfold validSegment;decide)
    · rw [show 84-(b+c+d)+2=86-(b+c+d) by omega]
      exact each 86 35 2 (by unfold validSegment;decide)
    · rw [show 84-(b+c+d)+2+2=88-(b+c+d) by omega]
      exact each 88 33 2 (by unfold validSegment;decide)
    · rw [show 84-(b+c+d)+2+2+2=90-(b+c+d) by omega]
      exact each 90 31 2 (by unfold validSegment;decide)
    · rw [show 84-(b+c+d)+2+2+2+2=92-(b+c+d) by omega]
      exact each 92 29 2 (by unfold validSegment;decide)
    · rw [show 84-(b+c+d)+2+2+2+2+2=94-(b+c+d) by omega]
      exact each 94 27 2 (by unfold validSegment;decide)
    · rw [show 84-(b+c+d)+2+2+2+2+2+2=96-(b+c+d) by omega]
      exact each 96 25 2 (by unfold validSegment;decide)
  simp only [hc,false_and,ite_false,sum_const_zero]

def extraFee (m b c d n v l : ℕ) :=
  ramp (m-(n-v)-Tickets.Joint.saved 39 11 17 (v-(b+c+d)) b c d) 1 l
def extraCol (p q _ c d n _ l : ℕ) :=
  loop (fun i => q-p*(n+i)) l

theorem fee_rows (m : ℕ) : rows 39 11 (clipped (baseFee m) (extraFee m)) = bill m := by
  refine count_rows _ _ _ ?_ ?_
  · intro b c d
    rw [base_eq]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [charge,deg_eq]
    change _ = Tickets.Joint.fee 39 11 17 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
    rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]
  intro b c d n v l ok h
  obtain ⟨hv,hn,hh⟩ := ok
  rw [extraFee,ramp_eq (by decide)]
  refine sum_congr rfl fun j hj => ?_
  rw [charge,deg_eq]
  let i := n-(b+c+d)+j
  change _ = Tickets.Joint.fee 39 11 17 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  have he : offset (i+b+c+d) = n-v+j := by
    rw [offset,show i+b+c+d=n+j by unfold i;omega,ite_eq_right (by omega),hh j (mem_range.mp hj)]
    omega
  rw [he,show i-(n-v+j)=v-(b+c+d) by unfold i;omega,Tickets.Joint.fee]
  omega

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 39 11 (clipped (rowCols 83 p q) (extraCol p q)) = heightSum p q := by
  refine count_rows _ _ _ ?_ ?_
  · intro b c d
    rw [rowCols,ramp_eq hp]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [availability,deg_eq,←Nat.sub_add_eq]
    change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
    rw [show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]
  intro b c d n v l ok h
  have hv := ok.1
  rw [extraCol,loop_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [availability,deg_eq]
  change _ = q-p*(n-(b+c+d)+j+b+c+d)
  rw [show n-(b+c+d)+j+b+c+d=n+j by omega]

end FS16Scalar7109.Contact.JointSeed
end
end
end

/- ScalarJointTable -/
set_option linter.all false
section
set_option Elab.async false
set_option linter.all false
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
open FS16Aster71

section
noncomputable section
open FS16Aster71
namespace FS16Scalar7109.Contact.JointSeed
open Finset
open scoped Classical

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 11 then
    loop (fun c => loop (fun b => g b c d) (39-3*d-2*c+1)) ((39-3*d)/2+1) else 0
def capacity := clipped (rowCols 83 131071 (72*178315)) (extraCol 131071 (72*178315))
def demand := clipped (baseFee 72) (extraFee 72)

theorem sum0 : subtotal capacity 0 = 170690077255 ∧ subtotal demand 0 = 578399 := by decide +kernel
theorem sum1 : subtotal capacity 1 = 148900402994 ∧ subtotal demand 1 = 521831 := by decide +kernel
theorem sum2 : subtotal capacity 2 = 128259708283 ∧ subtotal demand 2 = 465599 := by decide +kernel
theorem sum3 : subtotal capacity 3 = 108822955050 ∧ subtotal demand 3 = 409709 := by decide +kernel
theorem sum4 : subtotal capacity 4 = 90645105223 ∧ subtotal demand 4 = 354287 := by decide +kernel
theorem sum5 : subtotal capacity 5 = 73781120730 ∧ subtotal demand 5 = 299579 := by decide +kernel
theorem sum6 : subtotal capacity 6 = 58285963499 ∧ subtotal demand 6 = 245951 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 44660115275 ∧ subtotal demand 7 = 196024 := by decide +kernel
theorem sum8 : subtotal capacity 8 = 32523890784 ∧ subtotal demand 8 = 148512 := by decide +kernel
theorem sum9 : subtotal capacity 9 = 22388919084 ∧ subtotal demand 9 = 106464 := by decide +kernel
theorem sum10 : subtotal capacity 10 = 13866003220 ∧ subtotal demand 10 = 68707 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 7480959308 ∧ subtotal demand 11 = 38760 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 0 ∧ subtotal demand 12 = 0 := by decide +kernel
theorem sum13 : subtotal capacity 13 = 0 ∧ subtotal demand 13 = 0 := by decide +kernel

def subtotals : List (ℕ × ℕ) := [
  (170690077255,578399),
  (148900402994,521831),
  (128259708283,465599),
  (108822955050,409709),
  (90645105223,354287),
  (73781120730,299579),
  (58285963499,245951),
  (44660115275,196024),
  (32523890784,148512),
  (22388919084,106464),
  (13866003220,68707),
  (7480959308,38760),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<14) :
    subtotal capacity i = cols i ∧ subtotal demand i = fees i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<14 → subtotal g i = data i) :
    rows 39 11 g = loop data 14 := by
  unfold rows
  rw [show 39/3+1=14 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+149386337) :
    a = 262144*b+149386337 := by rw [ha,hb,he]

theorem surplus :
    heightSum 131071 (72*178315) = 262144 * bill 72 + 149386337 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 131071 by decide) (72*178315)).symm.trans hc
  have hb := (fee_rows 72).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ (vault pin msg 72 97 39 11 131071 (72*178315) ⊓ collect k 131071 (72*178315)),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end FS16Scalar7109.Contact.JointSeed
end
end
section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

def grid (ρ : K →+* k) := fun i => ρ (P1.node i)
def word (ρ : K →+* k) (fam : Family) := fun i => ρ (fam.r i)
def fieldJet (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (z : K) := point E ((fam.g z).map ρ)

theorem grid_inj (ρ : K →+* k) : Function.Injective (grid ρ) :=
  ρ.injective.comp P1.node.injective

variable [CharP k 2130706433]

theorem sample_order {g : ℕ} (hz : z ∈ fam.labels)
    (hp : (fam.g z).natDegree ≤ d) (hg : d+g = 178315)
    (hf : altitude d F + g*j < m*178315) (ha : accepts (grid ρ) (word ρ fam) m F) :
    toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  obtain ⟨s,hs,hc⟩ := fam.choose_hits hz
  refine order_at (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans hp)
    (hc.trans hg.symm) ?_ (by rw [hc];exact hf) ha
  intro i hi
  rw [grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
  rfl

theorem new_seed (ρ : K →+* k) (fam : Family) (hcount : 10000000000000000 = fam.labels.card) (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) :
    ∃ F : Form k,Seed fam (fieldJet E ρ fam) F ∧ accepts (grid ρ) (word ρ fam) 72 F := by
  obtain ⟨F,hF,hn⟩ := JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF.1
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 11 ≤ 39) hb)
  refine ⟨F,⟨hn,hd,hi,hh,(fun z hz => ?_),hcount⟩,ha⟩
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=47244) hz (hdeg hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha

end FS16Scalar7109.Contact
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

def boundaryRow (k : Type) [Field k] (d n : ℕ) : Form k →ₗ[k] (Shape → k) where
  toFun R x := (R.coeff x).coeff (n-d*x.degree)
  map_add' R S := by
    ext x : 1
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add,Pi.add_apply]
  map_smul' c R := by
    ext x : 1
    rw [inner_smul,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul]

theorem physical_height (hp : F ∈ physical k a w l d (n+1)) (x : Shape) :
    (F.coeff x).natDegree ≤ n-d*x.degree := by
  by_cases hx : x ∈ F.support
  · have := (phys_mem.mp hp _ hx).2
    omega
  rw [notMem_support_iff.mp hx,Polynomial.natDegree_zero]
  exact Nat.zero_le _

theorem boundary_fall (hf : F ∈ vault pin msg m a w l d (n+1))
    (he : boundaryRow k d n F = 0) : F ∈ vault pin msg m a w l d n := by
  obtain ⟨hp,ha⟩ := mem_vault.mp hf
  refine mem_vault.mpr ⟨phys_mem.mpr fun x hx => ?_,ha⟩
  obtain ⟨hb,hh⟩ := phys_mem.mp hp _ hx
  refine ⟨hb,?_⟩
  by_contra he'
  have h₀ : (F.coeff x).coeff (n-d*x.degree) = 0 := congrFun he x
  rw [show n-d*x.degree=(F.coeff x).natDegree by omega,Polynomial.coeff_natDegree] at h₀
  exact Polynomial.leadingCoeff_ne_zero.mpr (mem_support_iff.mp hx) h₀

theorem boundary_rank (pin msg : ι → k) (m a w l d n : ℕ) :
    finrank k (vault pin msg m a w l d (n+1)) ≤
      finrank k ((vault pin msg m a w l d (n+1)).map (boundaryRow k d n)) +
      finrank k (vault pin msg m a w l d n) :=
  cut_dim _ fun _ hf he => boundary_fall hf he

end FS16Scalar7109.Contact
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {ι : Type} [Fintype ι] {W : ι → Form k}

theorem physical_relation (hf : ∀ i,W i ∈ physical k a w l d (n+1))
    (hi : LinearIndependent k (fun i => boundaryRow k d n (W i)))
    (p : ι → Polynomial k) (hh : ∑ i,cc (p i)*W i = 0) (i : ι) : p i = 0 := by
  by_contra he
  let S := Finset.univ.filter (fun j => p j ≠ 0)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S (fun j => (p j).natDegree)
    ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hj' := (mem_filter.mp hj).2
  have hle (i : ι) : (p i).natDegree ≤ (p j).natDegree := by
    by_cases h : p i = 0
    · rw [h,Polynomial.natDegree_zero]
      exact Nat.zero_le _
    exact hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)
  apply Polynomial.leadingCoeff_ne_zero.mpr hj'
  rw [←Polynomial.coeff_natDegree]
  refine Fintype.linearIndependent_iff.mp hi (fun i => (p i).coeff (p j).natDegree) ?_ j
  ext x : 1
  have hh' := congrArg (fun P : Form k =>
    (P.coeff x).coeff ((p j).natDegree+(n-d*x.degree))) hh
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,Polynomial.finsetSum_coeff,
    MvPolynomial.coeff_zero,Polynomial.coeff_zero] at hh'
  rw [Finset.sum_apply]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hh'
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (hle i) (physical_height (hf i) x)]
  rfl

theorem boundary_independent (hf : ∀ i,W i ∈ physical k a w l d (n+1))
    (hi : LinearIndependent k (fun i => boundaryRow k d n (W i))) :
    LinearIndependent E (fun i => toE (W i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨q,hq,p,hp⟩ := clear_scalar (E:=k) c
  have hh : ∑ j,cc (p j)*W j = 0 := by
    apply base_inj (E:=E)
    rw [map_sum,map_zero]
    have he := congrArg (fun F : MvPolynomial Coord E => ν q • F) hc
    rw [smul_zero,Finset.smul_sum] at he
    refine Eq.trans (sum_congr rfl fun j _ => ?_) he
    rw [map_mul,map_C,hp,smul_smul,Algebra.smul_def,algebraMap_eq]
  have he := physical_relation hf hi p hh i
  exact (mul_eq_zero.mp ((hp i).symm.trans (by rw [he,map_zero]))).resolve_left hq

end FS16Scalar7109.Contact
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {ι : Type} {pin msg : ι → k}

def strata (E : Type) [Field E] [Algebra (Polynomial k) E] (pin msg : ι → k) (m a w d n : ℕ) :=
  Submodule.span E ((MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)) ''
    (vault pin msg m a w w d n : Set (Form k)))

theorem vault_cap (hF : F ∈ vault pin msg m a w w d n) :
    toE F ∈ flat.frame E a w := by
  rw [flat_mem,base_degree,base_index]
  exact full_box.mp (phys_le (mem_vault.mp hF).1)

theorem strata_cap : strata E pin msg m a w d n ≤ flat.frame E a w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  exact vault_cap hF

instance strata_finite : Module.Finite E (strata E pin msg m a w d n) :=
  Submodule.finiteDimensional_of_le strata_cap

theorem strata_step (hn : n < t) :
    finrank k (vault pin msg m a w w d (n+1)) ≤
      finrank E (strata E pin msg m a w d t) + finrank k (vault pin msg m a w w d n) := by
  refine (boundary_rank ..).trans (Nat.add_le_add_right ?_ _)
  let V := vault pin msg m a w w d (n+1)
  let W := V.map (boundaryRow k d n)
  let B := Module.finBasis k W
  have hm (i : Fin (finrank k W)) :
      ∃ p ∈ V,boundaryRow k d n p = (B i).val := (B i).property
  choose p hp he using hm
  have hi : LinearIndependent k (fun i => boundaryRow k d n (p i)) := by
    simp_rw [he]
    exact B.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have hj := boundary_independent (E:=E) (fun i => (mem_vault.mp (hp i)).1) hi
  have hs : Submodule.span E (Set.range fun i => toE (p i)) ≤ strata E pin msg m a w d t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine Submodule.subset_span ⟨p i,?_,rfl⟩
    obtain ⟨h₁,h₂⟩ := mem_vault.mp (hp i)
    obtain ⟨h₃,h₄⟩ := (physical_iff (Nat.succ_pos _)).mp h₁
    exact mem_vault.mpr ⟨(physical_iff ((Nat.zero_le _).trans_lt hn)).mpr
      ⟨h₃,h₄.trans_le hn⟩,h₂⟩
  have h := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hj,Fintype.card_fin] at h
  exact h

end FS16Scalar7109.Contact
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

def heightAt (m j : ℕ) := m*178315-47244*j

def tier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 131071 (heightAt m j)

theorem short_row (hf : F ∈ physical k 7619 3284 3284 131071 n)
    (hn : n ≤ 5645*178315) : ShortEq k (toE F) := by
  refine ⟨F,10903,5645*178315+1055*7619,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw

variable [CharP k 2130706433]

theorem vault_order (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 131071 (heightAt m j))
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < heightAt m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=47244) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
  rw [Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
  rw [hf,map_zero]
  exact zero_mem _

theorem tier_stage (ρ : K →+* k) (fam : Family) (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) (m a w j : ℕ) :
    Stage fam.labels (fieldJet E ρ fam) a w (j+1) (tier E ρ fam m a w j) := by
  refine ⟨strata_cap,?_⟩
  intro R hR z hz
  have hs : tier E ρ fam m a w j ≤ (thick (fieldJet E ρ fam z) (j+1)).restrictScalars E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,rfl⟩
    exact vault_order hdeg hF hz
  exact hs hR

theorem tier_short (ρ : K →+* k) (fam : Family) (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) (j : ℕ) :
    tier E ρ fam 5645 7619 3284 j ≤
      Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    short_row (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => vault_order hdeg hF hz⟩

end FS16Scalar7109.Contact
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem tally_step {U : ℕ → ℕ} (h : ∀ i < n,U (i+1) ≤ m+U i) (hj : j ≤ n) :
    U n ≤ U j+(n-j)*m := by
  induction n, hj using Nat.le_induction with
  | base => simp
  | succ n hle ih =>
    have hh := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _)))
    rw [Nat.succ_sub hle,Nat.succ_mul]
    exact (h n (Nat.lt_succ_self _)).trans (by omega)

theorem tally (U V : ℕ → ℕ) (n g N : ℕ) (h₀ : U 0=0)
    (h : ∀ j,∀ i < n-g*j,U (i+1) ≤ V j + U i) (hl : V N=0) :
    U n ≤ g * ∑ j ∈ range N,V j := by
  have hh (a : ℕ) : U n ≤ U (n-g*a) + g * ∑ j ∈ range a,V j := by
    induction a with
    | zero => simp
    | succ a ih =>
      have he := tally_step (h a)
        (show n-g*(a+1) ≤ n-g*a by rw [Nat.mul_succ];omega)
      have hb : n-g*a-(n-g*(a+1)) ≤ g := by rw [Nat.mul_succ];omega
      rw [sum_range_succ,mul_add g _ (V a)]
      have hm := Nat.mul_le_mul_right (V a) hb
      omega
  have he := tally_step (h N) (Nat.zero_le _)
  rw [hl,h₀,mul_zero,add_zero] at he
  have := hh N
  omega

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433]

theorem tier_bill (ρ : K →+* k) (fam : Family) (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) (m a w : ℕ) :
    columns a w w 131071 (m*178315) ≤
      262144*cost a w w m + 47244*∑ j ∈ range a,finrank E (tier E ρ fam m a w j) := by
  have h := vault_bound (grid ρ) (word ρ fam) m a w w 131071 (m*178315)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 131071 n))
    (fun j => finrank E (tier E ρ fam m a w j)) (m*178315) 47244 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(tier_stage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

end FS16Scalar7109.Contact
end
end
end
