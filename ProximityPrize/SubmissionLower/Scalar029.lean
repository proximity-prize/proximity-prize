-- Adapted from the Koala 71.01 proof for the scalar case of 71.02. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Scalar024
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

open Aster71

set_option Elab.async true
section
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false

/- AsterLocus71 -/
section
/-! Sample counts on physical factors and the additive price over all irreducible factors. Index-zero factors are paid for by their ordinary degree. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7102.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers
open Layers Koala73.Protocol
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

end Scalar7102.Raw
end
end

/- AsterExcess71 -/
section
/-! If a test cannot pay for the complement, extract an exceptional prime outside all previously selected equations. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7102.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers
open Layers Koala73.Protocol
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
  prior : Prior (toE D) f.labels y 47964 20240 W.r W.t W.z

structure Excess (f : Family) (y : K → Coord → E)
    (R D H : MvPolynomial Coord (Polynomial k)) (W : Trial) : Prop extends Atom R H where
  joint : D*H ∣ R
  large : W.price (index H) < (sites f y D H).card

theorem Seed.search (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : 92 + W.price (36-index D) < (rest f y D).card) :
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
  have hu := W.price_mono (show index F ≤ 36-index D by omega)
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

end Scalar7102.Raw
end
end

/- AsterRichAtom71 -/
section
/-! Exceptional factors retain their full set of samples. A new nondivisible factor can be charged in a further test. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7102.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers
open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def Offset (b u n z : ℕ) :=
  slice b u 47964 20240 < ((z:ℚ)+1)*((n:ℚ)-discard b u)

structure Rich (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    (n : ℕ) : Prop extends Atom R H where
  full : Full f y (toE H) H.totalDegree (index H) (hits f y H)
  access : Accessible (Ideal.span {toE H})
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
  obtain ⟨hf,ha,hl⟩ := hw.focus g h.incidence hd.prior
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by omega) (by omega)
    (h.toAtom.box hr) (by decide) h.large.le
  have he := sites_subset f y D H
  exact ⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
    fun _ hz => (mem_filter.mp hz).2⟩,hf.active,hf.small⟩,ha,
    h.large.trans_le (card_le_card he)⟩,hl⟩

end Excess

namespace Rich
variable (h : Rich f y R H n)
include h

theorem prior (g : Setup f y) {z : ℕ} (ho : Offset H.totalDegree (index H) n z) :
    Prior (toE H) f.labels y 47964 20240 H.totalDegree (index H) z := by
  apply h.full.prior g
  exact lt_of_lt_of_le ho (mul_le_mul_of_nonneg_left
    (sub_le_sub (Nat.cast_le.mpr h.large.le) le_rfl) (by positivity))

theorem reserve (g : Setup f y) (hb : W.r ≤ H.totalDegree) (hu : W.t ≤ index H)
    (ho : Offset H.totalDegree (index H) n W.z) : Reserve f y R H W :=
  ⟨h.divides,(h.prior g ho).narrow le_rfl le_rfl hb hu le_rfl⟩

end Rich
end Scalar7102.Raw
end
end

/- AsterRetry71 -/
section
/-! The first and second complementary tests. Products of selected primes reduce both residual degrees before searching for a further exception. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7102.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers
open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def target : ℕ := 29500000000000000
def millionBillion (n : ℕ) := n*1000000000000000

theorem Seed.retry (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : (hits f y D).card + 92 + W.price (36-index D) < target) :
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
    (he : i+j+92+V.price (36-index D-index H) < target) :
    ∃ G,Excess f y R (D*H) G V := by
  apply hr.retry g h.joint
  rw [hits,locus_mul,index_mul hD.prime.ne_zero h.prime.ne_zero,←Nat.sub_sub]
  have hb := (card_union_le (hits f y D) (hits f y H)).trans (Nat.add_le_add hl hh)
  unfold hits at hb
  omega

end Scalar7102.Raw
end
end

/- AsterGraphStop71 -/
section
/-! Two graph inequalities suffice to rule out a small exceptional factor. At index five the second one is needed only for a mixed leading coefficient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7102.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers
open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def graphSpeed (b u : ℕ) := max (b-1) (u-2)

structure GraphStop (b u n : ℕ) (both : Bool) : Prop where
  low : 3 ≤ u
  high : u ≤ 5
  degree : b ≤ 18
  main : 560000000000000*firstCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u ≤ n
  mixed : both = true → u=5 →
     560000000000000*secondCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u ≤ n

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
  let A := ((n:ℚ)-discard b u)/560000000000000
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

theorem force_mixed (g : Concrete k f y) (hr : Seed f y R)
    (hx : GraphStop H.totalDegree (index H) m false) : mixedLead E H :=
  Classical.byContradiction fun hn => h.large.not_ge (h.graph g hr hx (fun he => (hn he).elim))

end Rich
end Scalar7102.Raw
end
end

/- AsterPriority71 -/
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7102.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers
open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def primary : Trial := ⟨81,0,0,0,[13,10,3]⟩

def possible (W : Trial) (b u : ℕ) :=
  3 ≤ u ∧ u ≤ 36 ∧ u ≤ 3*b ∧ b ≤ W.limit u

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
    (primary.price_mono (Nat.sub_le 36 _)) _) (by decide)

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

end Scalar7102.Raw
end
end

/- AsterCascade71 -/
section
/-! A second exceptional prime reduces the available budget a second time. The last test's exceptions are settled by the graph bounds. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7102.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers
open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

variable {V : Trial} {e v j₀ : ℕ}

structure Pair (W V : Trial) (b u n e v : ℕ) : Prop where
  degree : V.r ≤ b+e
  order : V.t ≤ u+v
  first : Offset b u (primary.price u) V.z
  second : Offset e v (W.price v) V.z
  fee : ∃ m : ℕ,n+m+92+V.price (36-u-v) < target ∧
    (GraphStop e v m true ∨ u ≤ 4 ∧ 5 ≤ v ∧ primary.price v ≤ m)

structure Cascade (W V : Trial) (b u n : ℕ) : Prop where
  degree : W.r ≤ b
  order : W.t ≤ u
  initial : Offset b u (primary.price u) W.z
  need : n+92+W.price (36-u) < target
  candidates : ∀ e v,possible W e v → GraphStop e v (W.price v) true ∨ Pair W V b u n e v
  last : ∀ e v,possible V e v → GraphStop e v (V.price v) true

namespace Leader
variable (h : Leader f y R H) (hr : Seed f y R)
include h hr

theorem second_fee (g : Concrete k f y)
    (hg : Rich f y R G (W.price (index G)))
    (hp : Pair W V H.totalDegree (index H) n G.totalDegree (index G)) :
    ∃ m : ℕ,(hits f y G).card ≤ m ∧
      n+m+92+V.price (36-index H-index G) < target := by
  obtain ⟨m,hm,hg'⟩ := hp.fee
  refine ⟨m,?_,hm⟩
  rcases hg' with he|⟨hu,hv,he⟩
  · exact hg.graph g hr he (fun _ => rfl)
  exact (h.choice hu G hg.toAtom hv).trans he

theorem accumulate (g : Concrete k f y) (hw : W.Checked) (hv : V.Checked)
    (hc : Cascade W V H.totalDegree (index H) n) : Rich f y R H n := by
  refine ⟨h.toAtom,h.full,h.access,lt_of_not_ge fun hn => ?_⟩
  have hd := h.toRich.reserve g.toSetup hc.degree hc.order hc.initial
  obtain ⟨G,hG⟩ := hr.retry g.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 92) _) hc.need)
  obtain ⟨hg,hg'⟩ := hG.focus g hr hw hd
  rcases hc.candidates _ _ (hg.possible hr hg') with he|hp
  · exact hg.reject g hr he
  obtain ⟨m,hm,hl⟩ := h.second_fee hr g hg hp
  have hd' := hG.reserve g.toSetup h.toRich hg hp.degree hp.order hp.first hp.second
  obtain ⟨Q,hQ⟩ := hr.retry_two g.toSetup hG h.toRich hn hm hl
  obtain ⟨hq,hq'⟩ := hQ.focus g hr hv hd'
  exact hq.reject g hr (hc.last _ _ (hq.possible hr hq'))

end Leader
end Scalar7102.Raw
end
end

/- AsterIntegerFee71 -/
section
/-! Cleared integer formulas for the chart volume and mixed degree. Each natural subtraction is justified before numerical use. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7102.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def hv (b u s : ℕ) :=
  let v := vRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def mv (b u s a w : ℕ) :=
  let v := vRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)

def fee (b u a w : ℕ) := 116800^2*mv b u (originRate b u) a w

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
  fee b u 47964 20240 + (z+1)*fee b u b u < (z+1)*720*n

instance : Decidable (Below b u a w n) := by unfold Below;infer_instance
instance : Decidable (Ahead b u n z) := by unfold Ahead;infer_instance

theorem Below.sound (h : Below b u a w n) : slice b u a w < n := by
  have he : (fee b u a w:ℚ) < 720*n := by exact_mod_cast (show fee b u a w < 720*n from h)
  rw [fee_eq] at he
  linarith only [he]

theorem Ahead.sound (h : Ahead b u n z) : Offset b u n z := by
  have he : (fee b u 47964 20240:ℚ)+((z:ℚ)+1)*fee b u b u < ((z:ℚ)+1)*720*n := by
    unfold Ahead at h
    exact_mod_cast h
  rw [fee_eq,fee_eq] at he
  unfold Offset Layers.discard
  linarith only [he]

end Scalar7102.Tests
end
end

/- AsterIntegerGraph71 -/
section
/-! A pair of natural number tests for a graph and one for the projection to fewer variables. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7102.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def graphI (b u n : ℕ) (both : Bool) :=
  let s := graphSpeed b u
  let v := u-2
  3 ≤ u ∧ u ≤ 5 ∧ b ≤ 18 ∧
  560000000000000*180*(6*s*v^2)+fee b u b u ≤
    720*n + 560000000000000*180*(3*v^3) ∧
  (both = true → u = 5 →
    560000000000000*180*(4*s*v^2+(2*v-1)*(4*s*v))+fee b u b u ≤
      720*n + 560000000000000*180*((2*v-1)*(3*v^2)))

instance {both : Bool} : Decidable (graphI b u n both) := by
  unfold graphI
  dsimp only
  infer_instance

theorem graph_cleared {p q : ℕ}
    (h : 560000000000000*180*p+fee b u b u ≤ 720*n+560000000000000*180*q) :
    560000000000000*(((p:ℚ)-q)/4)+Layers.discard b u ≤ n := by
  have he : (560000000000000:ℚ)*180*p+fee b u b u ≤ 720*n+560000000000000*180*q := by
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

def projectedI (b u s v n : ℕ) :=
  116800^2*(2*b*v^2+4*u*v*s) < 4*n + 116800^2*(3*u*v^2)

instance : Decidable (projectedI b u s v n) := by unfold projectedI;infer_instance

theorem projected_sound (h : projectedI b u s v n) : projectedCost b u s v < n := by
  have ht : (116800:ℚ)^2*(2*b*(v:ℚ)^2+4*u*v*s) <
      4*n+116800^2*(3*u*(v:ℚ)^2) := by
    unfold projectedI at h
    exact_mod_cast h
  unfold projectedCost
  linarith only [ht]

end Scalar7102.Tests
end
end

end
