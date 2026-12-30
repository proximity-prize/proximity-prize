import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.Slateord7_8
import ProximityPrize.SubmissionLower.Arc028
import ProximityPrize.SubmissionLower.BevelQuartic
import ProximityPrize.SubmissionLower.Arc025
import ProximityPrize.SubmissionLower.Arc024
import ProximityPrize.SubmissionLower.Slateord6_19

set_option linter.all false
set_option Elab.async false

section UnitLinearGraph
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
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


open Aster71.Clipped

theorem kept3 (h : WeightCap tag 0 Q) : active Q 2 := by
  have he : tag=mask 2 := by funext j;fin_cases j <;> rfl
  rw [he] at h
  exact kept_iff.mp h

theorem linear_constant (h : WeightCap tag 1 Q) (hd : pderiv 3 Q = 0) : active Q 2 := by
  intro i hi
  by_contra hn
  have h₃ : i=3 := by fin_cases i <;> first | rfl | contradiction
  subst i
  obtain ⟨x,hx,hx'⟩ := coord_term hi
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := h _ hx
  rw [tag_eq,Finsupp.add_apply,Finsupp.single_eq_same] at he
  have ht : y 3 = 0 := by omega
  apply mem_support_iff.mp hx
  have hc := congrArg (fun f : MvPolynomial Coord E => f.coeff y) hd
  simp [coeff_pderiv,ht] at hc
  exact hc

theorem split_linear (h : endWeight Q ≤ 1) :
    active (pderiv 3 Q) 2 ∧ active (Q-pderiv 3 Q*MvPolynomial.X 3) 2 := by
  have hQ : WeightCap tag 1 Q := Finset.sup_le_iff.mp h
  have hA : WeightCap tag 0 (pderiv 3 Q) := hQ.pd 3
  have ha := kept3 hA
  refine ⟨ha,linear_constant (hQ.sub (hA.mul (WeightCap.var 3))) ?_⟩
  rw [map_sub,pderiv_mul,ha.silent (by decide)]
  simp

theorem graph_decompC (h : Law Q 3 b (v+2)) (hv : 0 < v) (ht : endWeight Q ≤ 1) (hm : pderiv 2 (pderiv 3 Q)=0)
    (hs : v ≤ s) (hb : b ≤ s+1) :
    ∃ G : Graph E,G.law = Q ∧ G.Bounded s v := by
  let A := pderiv 3 Q
  let C₀ := Q-A*MvPolynomial.X 3
  have hi : WeightCap Fin.val (v-1) A := by
    have h' := h.index.pd 3
    change WeightCap Fin.val (v+2-3) A at h'
    exact h'.mono (by omega)
  have hA : active A 2 := (split_linear ht).1
  have hA' : active (pderiv 2 A) 0 := by
    unfold A
    rw [hm]
    exact kept_iff.mp WeightCap.zero
  have he : WeightCap Fin.val (v+2) C₀ :=
    h.index.sub ((hi.mul (WeightCap.var 3)).mono (show v-1+3 ≤ v+2 by omega))
  have hd : active C₀ 2 := (split_linear ht).2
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

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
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

namespace Census.Model
open MvPolynomial
variable {a₀ c₀ : ℚ}

theorem graph_countC [CharP E 2130706433]
    (hm : Model B₀ R y (v₀+2))
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hsc : B₀.Scene R T j₀ (fun _ => 1) a₀ c₀)
    (hs : s ≤ 17) (hv : 0 < v₀) (hv' : v₀ ≤ 4) (ht : Clipped.endWeight R ≤ 1) (hmix : pderiv 2 (pderiv 3 R)=0) (hy : y ≤ s+1) (hw : v₀ ≤ s)
    (hd : pderiv 3 R ≠ 0) (hshort : ShortEq k R)
    (h₁ : firstCost s v₀ ≤ e) :
    (T.card:ℚ) ≤ 568400000000000*e + a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)) := by
  obtain ⟨G,rfl,hb⟩ := graph_decompC hm.law hv ht hmix hw hy
  let p := fun z => eval (j₀ z) (pderiv 3 G.law) = 0
  have hh : ∀ z ∈ T.filter (fun z => ¬p z),eval (j₀ z) G.law = 0 := by
    intro z hz
    simpa only [thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
  have ha : ∀ z ∈ T.filter (fun z => ¬p z),eval (j₀ z) G.A ≠ 0 := by
    intro z hz
    rw [←G.pd_law]
    exact (mem_filter.mp hz).2
  have hh' : G.a ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e := by
    rw [G.pd_law] at hmix
    exact fun h _ => (h hmix).elim
  have hg := Graph.regular_count hp (hj.sub (filter_subset _ _) le_rfl)
    hr hb (hs.trans (by decide)) hv' hh ha hshort h₁ hh'
  have hc := hm.derivative_bound hsc hd
  rw [←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
  exact add_le_add hg hc

end Census.Model

end Aster71
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Layers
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

namespace Full
variable (h : Full f y H b u T)
include h
theorem graph_countC (g : Concrete k f y) (hF : ShortEq k H) (hu : u = v+2)
    (hs : m ≤ 17) (hv : 0 < v) (hv' : v ≤ 4) (ht : Clipped.endWeight H ≤ 1) (hmix : pderiv 2 (pderiv 3 H)=0) (hy : b ≤ m+1) (hw : v ≤ m)
    (h₁ : firstCost m v ≤ A) :
    (T.card:ℚ) ≤ 568400000000000*A + discard b u := by
  subst u
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [discard,←hg.convert]
  exact (h.model hg.toRoom).graph_countC g.properties (g.jets_at h.inside)
    g.rates (h.unit g.toSetup hg) hs hv hv' ht hmix hy hw h.derivative hF h₁

end Full

end Aster71.Layers

namespace Aster71.Tests
open Layers Raw Census

theorem sixth_cost {b : ℕ} (hl : 2≤b) (hu : b≤15) :
    568400000000000*firstCost (↑(max 4 (b-1):ℕ)) 4 + discard b 6 ≤ income b 6 := by
  have h : 568400000000000*180*(6*(max 4 (b-1))*4^2)+fee b 6 b 6 ≤
      720*income b 6+568400000000000*180*(3*4^3) := by
    interval_cases b <;> decide +kernel
  have hh := graph_cleared h
  push_cast at hh
  unfold firstCost
  norm_num
  exact hh

end Aster71.Tests
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {G : Graph E}

theorem linear_axis (hp : Banner.principal φ H) (ht : Clipped.endWeight H ≤ 1)
    (hn : φ (pderiv 3 H) ≠ 0) : axis φ 3 ∈ roofField φ := by
  have hh := (hp H).mpr (dvd_refl _)
  have he : axis φ 3 = -φ (H-pderiv 3 H*MvPolynomial.X 3)/φ (pderiv 3 H) := by
    rw [eq_div_iff hn,axis,map_sub,map_mul,hh,zero_sub,neg_neg,mul_comm]
  rw [he]
  exact div_mem (neg_mem (floor_le (floor_active φ (split_linear ht).2)))
    (floor_le (floor_active φ (split_linear ht).1))

theorem linear_all (hp : Banner.principal φ H) (htop : Clipped.endWeight H ≤ 1) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) (z : Φ) : z∈roofField φ := by
  have hi (i : Coord) : axis φ i∈roofField φ := by
    by_cases h : i=3
    · subst i
      exact linear_axis hp htop hn
    exact floor_le (floor_axis φ (by omega))
  have hv (P : MvPolynomial Coord E) : φ P∈roofField φ := by
    induction P using MvPolynomial.induction_on with
    | C e => exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
    | add P Q hP hQ => rw [map_add];exact add_mem hP hQ
    | mul_X P i hP => rw [map_mul];exact mul_mem hP (hi i)
  obtain ⟨P,Q,hq,he⟩ := hφ z
  exact ((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)

theorem linear_multiplicity (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) (hd : Follows φ H d₀ δ) (htop : Clipped.endWeight H ≤ 1)
    (hm : pderiv 2 (pderiv 3 H)≠0) : Multiplicity φ δ 2 := by
  obtain ⟨D,hD,hf⟩ := has_flow hd hn
  have hx : Transcendental (base φ 2) (axis φ 2) := axis_trans (independent hp hn) 2
  refine double (fun z hz ht h => ?_)
  have hh := polynomial_motion hx ht h (linear_all hp htop hφ hn z) hD.polynomial (hf z hz)
  rw [hD.next 2 (by decide)] at hh
  exact proper_pole hp hm hh


end Aster71.Plane
end
end
end UnitLinearGraph

section UnitSixGraph
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Tests
open Layers Raw Census
theorem priceSixteen :
    568400000000000*firstCost 15 4 + discard 16 6 ≤ (income 16 6 : ℚ) := by
  have h : 568400000000000*180*(6*15*4^2)+fee 16 6 16 6 ≤
      720*income 16 6+568400000000000*180*(3*4^3) := by decide +kernel
  have hh := graph_cleared h
  push_cast at hh
  unfold firstCost
  norm_num at hh ⊢
  exact hh
end Aster71.Tests

namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP E 2130706433] [Infinite E]
  {fam : Family} {y : K → Coord → E} {R H : Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

theorem PrimeCase.close_sixteen (hh : PrimeCase fam y R H)
    (table : Concrete k fam y) (seed : Seed fam y R)
    (hi : Raw.index H = 6) (hl : 2 ≤ H.totalDegree) (hr : H.totalDegree ≤ 16)
    (ht : Clipped.endWeight (toE H) ≤ 1)
    (hd : pderiv 2 (pderiv 3 (toE H)) = 0) : False := by
  let m := max 4 (H.totalDegree-1)
  have hf := hh.full.graph_countC table (hh.toAtom.short seed)
    (show Raw.index H = 4+2 from hi) (show m≤17 by unfold m;omega)
    (by decide) (by decide) ht hd (by unfold m;omega) (by unfold m;omega)
    (show firstCost m 4 ≤ firstCost m 4 from le_rfl)
  rcases le_or_gt H.totalDegree 15 with he|he
  · have hb : (hits fam y H).card ≤ income H.totalDegree (Raw.index H) := by
      rw [hi] at hf ⊢
      exact (Nat.cast_le (α:=ℚ)).mp (hf.trans (sixth_cost hl he))
    exact hh.large.not_ge hb
  have hb : H.totalDegree = 16 := by omega
  have hm : m = 15 := by unfold m;omega
  rw [hi,hb,hm] at hf
  apply hh.large.not_ge
  rw [hb,hi]
  exact (Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only [Nat.cast_ofNat] using priceSixteen))

end Aster71.Contact
end
end
end UnitSixGraph

section UnitSlateord5_17
-- SixSurface

set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! For a linear highest derivative, one separant is sufficient for the full implicit motion. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

theorem linearSixCurve (hj : JetData family ξ u₀ d₀ J I₀ 3 n) (hm : Law H 3 b 6)
    (htop : Clipped.endWeight H ≤ 1)
    (hs : Speeds B₁ l s 4) (hb : b-1≤s) (hh : ∀ z∈I₀,eval (J z) H=0)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) (hr : r₁.Valid basis.d)
    (hn : 2*r₁.beta≤n) (hl : l≤r₁.c) :
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 ((r₁.c:ℚ)/l) := by
  have hv : active (pderiv 3 H) 2 := (split_linear htop).1
  have hx := fun z hz => simple_regular (hj.aligned z hz) (hh z hz) (he z hz) (hv.silent (by decide))
  have h₁ : (simple H d₀).Small B₁.S s := by
    rw [hs.first]
    exact simple_small (WeightCap.of_total hm.ordinary) (after_one 3) hb hs.ordinary
  have h₂ : (simple H d₀).Small B₁.T 4 := by
    rw [hs.second]
    exact simple_small hm.index (after_index 3) (by decide) (by decide)
  have hc := (simple H d₀).onCurve hx hj.init hj.constant hj.unit hj.char hj.fresh
    hj.inside hj.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
  refine hc.all hr hn hl ?_
  simpa only [Motion.flow,simple,eval_X] using hj.values

end Aster71.Coast
end
end
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem linearSixSurface (hm : Model B₁ H b 6)
    (htop : Clipped.endWeight H ≤ 1) (g : Concrete k₀ family J)
    (hx : Tile B₁ s 4) (hb : b-1≤s)
    (ht : I₀⊆family.labels) (hh : ∀ z∈I₀,eval (J z) H=0)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 (117790/(6:ℚ)) ∧
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 2 (117790^2/(6:ℚ)^2) := by
  have h₁ := g.rates.bounds.2.2.2.1
  have h₂ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := Coast.linearSixCurve (g.jets.sub ht (le_refl 3)) hm.law htop hx.speed hb hh he g.rates
    (by omega) (by omega)
  have hy : (g.rate.c:ℚ)+1≤117790 := by exact_mod_cast g.rates.bounds.2.2.2.2.1
  have hy' : (g.rate.c:ℚ)≤117790 := by linarith
  constructor
  · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
  refine (hc.surface (by omega) hx.speed.pos).mono ?_
  rw [div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_two]
  exact mul_le_mul hy' hy (by positivity) (by positivity)

theorem linearSixScene (h : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (htop : Clipped.endWeight H ≤ 1) (hx : Tile B₁ s 4) (hb : b-1≤s)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    B₁.Scene H I₀ J (fun _ => 1) ((117790:ℚ)^2/(6:ℚ)^2) (117790/(6:ℚ)) := by
  have h₁ : ∀ z∈I₀,H∈thick (J z) 1 := fun z hz => by
    rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
  have h₂ : 0<∑ _z∈I₀,(1:ℕ) := by simpa using card_pos.mpr h.nonempty
  obtain ⟨ha,hb⟩ := linearSixSurface (h.model hx.toRoom) htop g hx hb h.inside h.vanishes he
  exact ⟨h.prime,hx.toStandard,h₁,h₂,hb,ha,by positivity,by positivity⟩

end Aster71.Swell
end
end
end UnitSlateord5_17

section UnitLinearMotion
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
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

open MvPolynomial
variable {b₀ w₀ : ℕ}

open Coast

theorem simple_global (h : pderiv 3 (pderiv 3 R)=0) (d : Derivation ℤ E E) :
    Normal d (simple R d) := by
  change Implicit.delta d (after 3) R 3 (pderiv 3 R) = pderiv 3 R * dr d 1 (after 3) (pderiv 3 R)
  rw [Implicit.delta_formula,h,mul_zero,sub_zero]

theorem simple_parallel (d : Derivation ℤ E E) (R : MvPolynomial Coord E)
    (I : Ideal (MvPolynomial Coord E)) : Parallel d I (simple R d) (scalarMotion d R) := by
  intro F
  rw [sub_eq_zero.mpr (show _ = _ from ?_)]
  · exact I.zero_mem
  simp only [simple,scalarMotion,Implicit.motion,Motion.differential,dr_apply,mul_sum,mul_add,mul_assoc]

structure Sleek (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₂ : (scalarMotion d Q).Small B.T 7
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).check d basis ι u n r.x ∈ P

variable {P₀ : Ideal (MvPolynomial Coord E)} {j : K → Coord → E} {basis : f.Basis} {v₂ : ℕ} {B₁ : Box Coord}
  {U : MvPolynomial Coord E}

theorem Sleek.reconstruct (h : Sleek P₀ T basis ι u d j n r B₁ l s v₂ U)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ r.surface) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P₀ = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d U) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P₀ h.heavy.prime
  have hD : φ (scalarMotion d U).D ≠ 0 := by
    have h₀ : φ (pderiv 3 U) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (r.surface:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

theorem simple_scale_price (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 49584 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    60000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (49584:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (540000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*49584*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 540000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem Sleek.closed (h : Sleek D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 4 ≤ v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*7*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) (by decide) h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=60000000*v₀*L) (by
      norm_num [Nat.factorial]
      have hx : (4:ℚ)*L≤v₀*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
      linarith)
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply simple_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Aster71
end
end UnitLinearMotion

section UnitLinearRates
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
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

open MvPolynomial
variable {b₀ w₀ : ℕ}

open Coast

variable {steps extra price : ℕ}

theorem reserveSimple (hr : r.Valid b.d) (hb : b₀≤28) (hs : s≤54) :
    ∃ extra steps, ReserveFresh r b.d b₀ s (freshRate b₀ s) extra steps ∧
      63000 ≤ r.surface+extra := by
  obtain ⟨extra,steps,h⟩ := reserve_fresh (b₀:=b₀) (s:=s) hr (by omega) (by omega)
  by_cases hh : 63000 ≤ r.surface+extra
  · exact ⟨extra,steps,h,hh⟩
  have hc : r.c+1 ≤ 117790 := hr.bounds.2.2.2.2.1
  have he : r.surface + (63000-r.surface) = 63000 := by omega
  refine ⟨63000-r.surface,steps,⟨?_,?_,h.size,h.positive,h.tangent⟩,he.ge⟩
  · rw [he]
    exact (Nat.mul_le_mul_right _ hc).trans (by unfold freshRate;split_ifs <;> decide)
  · exact h.room.trans (Nat.mul_le_mul_left _ (by omega))

theorem Heavy.simpleFresh [CharP E 2130706433]
    (spec : ReserveFresh r b.d b₀ s price extra steps)
    (h : Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j₀ T 3 n)
    (hm : ∀ z ∈ T,(simple R d).Regular d (j₀ z))
    (hcost : 63000 ≤ r.surface+extra)
    (hs : Speeds B₀ l s v₀) (h₁ : (simple R d).Small B₀.S s)
    (h₂ : (simple R d).Small B₀.T v₀)
    (hv : 4 ≤ v₀) (hs' : v₀ ≤ s) (hmax : s ≤ 54)
    (hR : R ∈ D) (hq : Prime R) (hdeg : R.totalDegree ≤ b₀) (hbnd : b₀ ≤ 28)
    (hsep : pderiv 3 R ∉ D)
    (hf : (simple R d).check d b ι u n r.x ∉ Ideal.span {R}) :
    Tangent ((simple R d).differential d) D ∧ (simple R d).check d b ι u n r.x ∈ D := by
  let M₀ := simple R d
  let Q := M₀.check d b ι u n r.x
  obtain ⟨hb,hx,_,_,_,ht,_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ Q (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hw : 18809 < r.x := by omega
  have he := spec.room
  generalize hδ : (18809:ℕ) = δ₁ at hw he
  have hc := Motion.controlled h₁ h₂ hm
  have hQ : Still (M₀.differential d) D steps Q := h.still hfee
    (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) hc.deriv
  refine ⟨?_,hQ 0 spec.positive⟩
  have hzero : Tangent (M₀.differential d) (Ideal.span {R}) :=
    Tangent.principal (by
      change Implicit.delta d (after 3) R 3 R ∈ Ideal.span {R}
      rw [Implicit.delta_Q]; exact Ideal.zero_mem _)
  have hT := hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
    (Ideal.mem_span_singleton_self R)
  by_cases hl : affineDegree D ≤ 83000
  · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
      (p:=2130706433) (by decide) (by omega) ?_
    intro F hF hF'
    have hh : F.totalDegree ≤ 83000 := by exact_mod_cast hF'.trans hl
    have ht' : Tariff B₀ s v₀ F 62250 := by
      constructor
      · rw [hs.first]
        exact (WeightCap.of_total hh).mono (by omega)
      rw [hs.second]
      exact (weight_ordinary (k:=3) (fun i => by omega) _).mono (by omega)
    exact h.still ht' (t:=1) (by decide) (by omega)
      (fun z hz => thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
  apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
  have hd : Q.totalDegree ≤ (37236*37236+2*37236)*s := by
    have ht' := hfee.first
    rw [hs.first] at ht'
    have ha := hr.bounds.2.2.1
    have hw' : r.wt b.d ≤ 37236*37236+2*37236 :=
      (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
    exact (total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
  have hq' : (R.totalDegree:ℚ)*Q.totalDegree ≤ steps*83000 := by
    exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
  change (R.totalDegree:ℚ)*Q.totalDegree < _
  exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))

end Aster71
end
end UnitLinearRates

section UnitLinearFresh
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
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

open MvPolynomial
variable {b₀ w₀ : ℕ}

open Coast

theorem JetData.simple_surface [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 60000000000000000 ≤ T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ 6 s 4)
    (hdeg : Law R 3 b₀ 6) (htop : Clipped.endWeight R ≤ 1) (hmax : b₀ ≤ 28)
    (hb₀ : b₀-1 ≤ s) (hs' : 4 ≤ s) (hmax' : s ≤ 54) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((freshRate b₀ s:ℚ)^2/(6:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hW : (scalarMotion d R).Small Fin.val 7 := hdeg.second (by decide)
  have hf := h.ambientFresh hb hr ⟨ht,Or.inl (by decide)⟩ hq (hdeg.ordinary.trans (by omega : b₀ ≤ 30))
    hR hv ha hW (by decide) (by decide)
  have h₁ : (simple R d).Small B₀.S s := by
    rw [hs.first]
    exact simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hb₀ hs.ordinary
  have h₂ : (simple R d).Small B₀.T 4 := by
    rw [hs.second]
    exact simple_small hdeg.index (after_index 3) (by decide) (by decide)
  have h₃ : pderiv 3 (pderiv 3 R) = 0 := (split_linear htop).1.silent (by decide)
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve := linearSixCurve h hdeg htop hs hb₀ hv ha hr (by omega) (by omega)
  obtain ⟨extra,steps,spec,hcost⟩ := reserveSimple hr hmax hmax'
  refine RateCap.mono ?_ (spec.money (l:=6))
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s 4 6 ((r.c+1:ℚ)/6) (r.surface+extra) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hb' : b.d ≤ r.x := by have := hr.bounds; omega
  have hcomp (P : Ideal (MvPolynomial Coord E)) (hp : P.IsPrime) (hu : pderiv 3 R ∉ P)
      (htan : Tangent ((simple R d).differential d) P) :
      (simple R d).check d b ι (ν Polynomial.X) n r.x ∈ P ↔
      (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ P :=
    (simple_parallel d R P).check hp le_rfl hu (hp.mul_notMem hu hu) htan
      (simple_global h₃ d) (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
  have hzero : Tangent ((simple R d).differential d) (Ideal.span {R}) :=
    Tangent.principal (by
      change Implicit.delta d (after 3) R 3 R ∈ Ideal.span {R}
      rw [Implicit.delta_Q]; exact Ideal.zero_mem _)
  have haux := mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
    (fun hx => hsep (hD hx)) hzero).mp hf
  have hr' := fun z hz => simple_regular (h.aligned z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
  obtain ⟨htan,hsing⟩ := hH.simpleFresh spec hr (by omega) (h.sub hu (le_refl 3))
    hr' hcost hs h₁ h₂ (by decide) hs' hmax' hD' hq hdeg.ordinary hmax hsep haux
  have hI : Sleek D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 4 R :=
    ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
      by rw [hs.second]; exact hW,(simple_parallel d R D).tangent hp le_rfl hsep htan,
      (hcomp _ hp hsep htan).mp hsing⟩
  exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper (by decide) (by decide)
    (by decide) hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))

end Aster71
end
end UnitLinearFresh

section UnitSlateord5_15
-- SixLinearCost

set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


def linearSize (b : ℕ) := max 5 (b-1)

def linearGross (b u a w : ℕ) : ℕ :=
  (rate b u)^2*4*((6*u*a+6*w*b)*4+12*u*w*linearSize b-11*u*w*4)

def LinearPermit (b u a w z : ℕ) :=
  u=6 ∧ linearGross b u a w ≤ gross b u z 0 ∧
    linearGross b u (b-1) (u-2) ≤ gross b u (b-1) (u-2)

instance {z : ℕ} : Decidable (LinearPermit b u₁ a w z) := by unfold LinearPermit;infer_instance

theorem linearPrice {s t : ℕ} (hp : core b u₁) (hx : Tile B₁ (linearSize b) 4)
    (hg : linearGross b u₁ a w ≤ gross b u₁ s t) :
    ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w ≤ price b u₁ s t := by
  have h : 11*u₁*w*4 ≤ (6*u₁*a+6*w*b)*4+12*u₁*w*linearSize b := by
    have hv : 4≤linearSize b := by unfold linearSize;omega
    refine (Nat.mul_le_mul_left _ hv).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hx' : (linearGross b u₁ a w:ℚ) = 36*ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w := by
    unfold linearGross
    rw [Nat.cast_mul,Nat.cast_sub h]
    unfold ticket Aster71.Layers.charge
    rw [hx.x,hx.y]
    unfold Census.mixed
    push_cast
    ring
  have hy := gross_identity (bounds hp).2.2.2.2.2.1.le s t
  have hh : (linearGross b u₁ a w:ℚ) ≤ gross b u₁ s t := by exact_mod_cast hg
  linarith only [hx',hy,hh]

theorem linearRegular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hR : ShortEq k₀ H)
    (hu : u₁=6) (htop : Clipped.endWeight H ≤ 1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (linearSize b) 4 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117790/6) := by
  subst u₁
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩ := tile (by decide : 0 < 4) (show 4 < linearSize b by unfold linearSize;omega)
  have hb : b ≤ 28 := by unfold core narrow at hp; omega
  have hn : linearSize b ≤ 54 := by unfold linearSize;omega
  have hv : 4 ≤ linearSize b := by unfold linearSize;omega
  have hj := g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hj
  have hz := hj.simple_surface g.properties g.rates ht.1 hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb (le_max_right ..) hv hn
  have hrate : freshRate b (linearSize b) ≤ rate b 6 := by
    unfold rate horizontal linearSize freshRate
    split_ifs <;> omega
  have hcost : ((freshRate b (linearSize b):ℚ)^2/(6:ℚ)^2) ≤ (rate b 6:ℚ)^2/(6:ℚ)^2 := by
    gcongr
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((rate b 6:ℚ)^2/(6:ℚ)^2)
      (117790/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (linearSixSurface (hh.model hB.toRoom) htop g hB (le_max_right ..) hh.inside hh.vanishes he).1,
      by have : 0<rate b 6 := by unfold rate freshRate;split_ifs <;> decide
         positivity,by positivity⟩
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b 6:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

end Aster71.Swell
end
end
end UnitSlateord5_15

section UnitSlateord5_16
-- SixLinearRows

set_option autoImplicit false

section SixLinearRows
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

def lineChain (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest b u a 0 l e i x || nodeTestF b u a 0 l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest b u a 0 l e i x j y &&
      lineChain b u a w l e j y xs

theorem line_march (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : lineChain b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a 0 l e s z ∨ OfferF b u a 0 l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [lineChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [lineChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

theorem line_bound (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : lineChain b u a w l e i x xs=true) :
    Mixed b u a 0 l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := line_march he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)


def linearPage (b u a w l e z i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤cash b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b ∧ LinearPermit b u a w z) && lineChain b u z w l e i x xs

theorem linearPage_basic (h : linearPage b u a w l e z i x xs=true) :
    Basics b u a w l e ∧ LinearPermit b u a w z ∧ lineChain b u z w l e i x xs=true := by
  rw [linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩

structure LineCardM (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ z : ℕ, LinearPermit b u a w z ∧ ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
      ∀ t≤w,MixedLin b u z 0 l e t (r t)

theorem lineCardM (h : linearPage b 6 a w l e z i x xs=true)
    (hs : rowSeries (LinearRows.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c) :
    LineCardM b 6 a w l e c := by
  obtain ⟨ha,hp,hc⟩ := linearPage_basic h
  refine ⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRow,LinearRows.simple_eq ha.large ha.residual,
      rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
    simp_rw [LinearRows.count_eq ha.large ha.residual]
    exact hs
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := line_march ha.positive hk hc
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Aster71.Swell
end
end SixLinearRows

section BevelPlans
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
def PlanB (b u : ℕ) := ∃ a w l d c,Card b u a w l d c ∧ MapReady b u a w w w u u l d c

def PlanC (b u : ℕ) := ∃ a w z l d c,CardC b u a w z l d c ∧ MapReady b u a w z w 2 u l d c

def PlanD (b u r : ℕ) := ∃ a w z p l d c,CardD b u a w z p r l d c ∧ MapReady b u a w z p 2 r l d c

def PlanM (b u : ℕ) := ∃ a w l d c,LineCardM b u a w l d c ∧ MapReady b u a w w w u u l d c

end Aster71.Bevel
end BevelPlans
end UnitSlateord5_16

section UnitBevelSelectM
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem selectM (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.widthLin H*n<2*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+4) < shared l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hx hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (clear_price hh g hn hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  unfold shared
  gcongr


theorem selectMF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.widthLin H*n<2*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+4) < sharpened l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hx hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (clear_price hh g hn hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  unfold sharpened
  gcongr


theorem rejectM (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0) (hW : Banner.widthLin H=3)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : MixedLin b u₁ z₀ 0 l e n r)
    (hd : d≤1032) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47244*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho|ho⟩ := hs
  · rw [←hW] at hu
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectM hh g hn page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · rw [←hW] at hu
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectMF hh g hn page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
end UnitBevelSelectM

section UnitAffineCard
set_option autoImplicit false
noncomputable section
namespace Aster71.Swell.Affine
open Deck Tests
abbrev Scheme := (ℕ × ℕ × Bool) × Bool
variable {σ : Scheme} {b u₁ : ℕ}

def stride (σ : Scheme) := if σ.2 then 1 else if 30≤σ.1.1 then 1 else 2
def extraIncome (b u : ℕ) :=
  if b=17 ∧ u=6 then 220800000000000000 else if b=17 ∧ u=7 then 214500000000000000 else Tests.income b u
def amount (σ : Scheme) (b u : ℕ) := if σ.1.1 < 20 then extraIncome b u else 250140000000000000
def budget (σ : Scheme) (b u : ℕ) :=
  if 30≤σ.1.1 then (if σ.1.1=31 then Tests.income b u else if σ.1.1=30 then 250140000000000000 else extraIncome b u)
  else amount σ b u - 170000000000000
def verticalFast (r : ℕ) (m : Bool) := if r=7 ∧ m=true then 4 else if r=2 ∧ m=false then 2 else 3
def horizontalFast (χ r : ℕ) (m : Bool) (b : ℕ) := if r=7 ∧ m=true then max 4 (3*b-7) else max 3 (if r=2 ∧ χ=15 ∧ b=12 then (if m=true then 18 else 30) else if r=2 ∧ m=true then 2*b-5 else if r=3 ∧ 12≤b then (if m=true then 3*b-17 else 3*b-10) else 3*b-5)
def height (σ : Scheme) (u : ℕ) := if σ.2 then verticalFast σ.1.2.1 σ.1.2.2 else vertical u
def lengthX (σ : Scheme) (b u : ℕ) := if σ.2 then horizontalFast σ.1.1 σ.1.2.1 σ.1.2.2 b else horizontal b u
def fastWage (n : ℕ) := 87853+(66*n+63)/64

theorem fastWage_bound (n : ℕ) (_hn : n≤782) :
    7718000000*(43200+n) ≤ fastWage n ^ 2 * 43200 := by
  have hh : 66*n ≤ 64*((66*n+63)/64) := by omega
  unfold fastWage
  nlinarith only [hh,Nat.zero_le n,Nat.zero_le (((66*n+63)/64)^2)]

theorem fastWage_pos (n : ℕ) : 0<fastWage n := by
  unfold fastWage
  omega

def wage (σ : Scheme) (b u : ℕ) := if σ.2 then fastWage (b*lengthX σ b u) else rate b u
def cost (σ : Scheme) (b u a w : ℕ) : ℚ :=
  let s := lengthX σ b u
  let t := height σ u
  (wage σ b u:ℚ)^2 * Census.mixed s t b u a w

def gross (σ : Scheme) (b u a w : ℕ) : ℕ :=
  let s := lengthX σ b u
  let t := height σ u
  wage σ b u ^ 2 * t * ((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)

def bill (σ : Scheme) (b u a w : ℕ) : ℕ := (gross σ b u a w + 35999999)/36000000

def billRate (σ : Scheme) (b u : ℕ) := bill σ b u (b-1) (u-2)

theorem gross_identity (ht : height σ u₁≤lengthX σ b u₁) (a w : ℕ) :
    (gross σ b u₁ a w:ℚ) = 36 * cost σ b u₁ a w := by
  have he : 11*u₁*w*height σ u₁ ≤
      (6*u₁*a+6*w*b)*height σ u₁+12*u₁*w*lengthX σ b u₁ := by
    refine (Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  unfold gross cost
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  unfold Census.mixed
  push_cast
  ring

theorem price_le (hp : core b u₁) (a w : ℕ) :
    cost σ b u₁ a w ≤ 1000000*(bill σ b u₁ a w:ℚ) := by
  have ht : height σ u₁ ≤ lengthX σ b u₁ := by
    unfold height lengthX
    split
    · unfold verticalFast horizontalFast;split_ifs <;> omega
    exact (bounds hp).2.2.2.2.2.1.le
  have he := gross_identity ht a w
  have hh : (gross σ b u₁ a w:ℚ) ≤ 36000000*(bill σ b u₁ a w:ℚ) := by
    exact_mod_cast (show gross σ b u₁ a w ≤ 36000000*bill σ b u₁ a w by unfold bill;omega)
  linarith only [he,hh]
def both (σ : Scheme) (b u a w l : ℕ) := 2*l*bill σ b u a w
def drift (σ : Scheme) (b u l : ℕ) := l*billRate σ b u

end Aster71.Swell.Affine
end
set_option autoImplicit false

section TiltOffer
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def fuel (σ : Scheme) (b u : ℕ) := budget σ b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 18

def cutTest (c m n t x y z r : ℕ) :=
  decide (1032*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1032) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1032*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (σ : Scheme) (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1032*k<y
  cap : y≤1032*l
  gain : Cut (fuel σ b u) (both σ b u a w l) (drift σ b u l)
    (1032*both σ b u a w l*47244) (k+1) (y-1032*k) y (y/1032)
  bend : Cut (fuel σ b u) (both σ b u a w l) (drift σ b u l)
    (1032*both σ b u a w l*hazard u) (k+1) (y-1032*k) e (y/1032)

theorem Offer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : Offer σ b u a w l e x y) (h₁ : Offer σ b u a w l e x' y') :
    Offer σ b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1032) (y'/1032)=blend θ y y'/1032 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1032*x) (y'-1032*x') = blend θ y y'-1032*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hS,hD] at hr
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hS,hD,blend.self] at hr

end Aster71.Swell.Affine
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (σ : Scheme) (b u a w l e k y : ℕ) :=
  let m := both σ b u a w l
  let n := drift σ b u l
  decide (1032*k<y ∧ y≤1032*l) &&
    cutTest (fuel σ b u) m n (1032*m*47244) (k+1) (y-1032*k) y y &&
    cutTest (fuel σ b u) m n (1032*m*hazard u) (k+1) (y-1032*k) e y

theorem node_sound (he : 0<e) (h : nodeTest σ b u a w l e k j=true) :
    Offer σ b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound (Nat.succ_pos k) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound (Nat.succ_pos k) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_succ,Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*τ*(τ-k))<c

theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c m n (1032*m*47244) (k+1:ℚ) (y-1032*k) y (y/1032))
    (hd : Cut c m n (1032*m*t) (k+1:ℚ) (y-1032*k) e (y/1032)) :
    Slash c m n k (1032/max 47244 ((t:ℚ)*y/e)) (y/1032) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1032-k=(y-1032*k)/1032 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1032*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1032*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer σ b u a w l e k y) :
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1032=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1032/κ,y/1032,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Aster71.Swell.Affine
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : core b u) (hl : l<18000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (fuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ) :
    Deck.shared l k μ τ (cost σ b u a w) (cost σ b u (b-1) (u-2)) ≤
      1000000*((fuel σ b u:ℚ)+18) := by
  let x := (k:ℚ)+1
  let D := μ*τ*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*cost σ b u a w ≤ 1000000*(both σ b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*cost σ b u (b-1) (u-2) ≤ 1000000*x*(drift σ b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both σ b u a w l:ℚ)+1000000*x*(drift σ b u l:ℚ))/(x*τ) =
      1000000*((both σ b u a w l:ℚ)/(x*τ)+(drift σ b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both σ b u a w l:ℚ)/(x*τ)+(drift σ b u l:ℚ)/τ+(both σ b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (σ : Scheme) (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*stride σ*(k+1) ∧ y<r+1 ∧ Offer σ b u a w l e k y

end Aster71.Swell.Affine
end
end

noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {x y : ℕ} {xs : List Node}

theorem Offer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : Offer σ b u a w l e i x) (h₁ : Offer σ b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      Offer σ b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.Affine
end
end TiltOffer

section TiltTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- In the second regime, split y / (2*k*(y-1032*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1032/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Turn c m n t x y z R) (h₁ : Turn c m n t x' y' z' R') :
    Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hP : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hT : blend θ (2*x) (2*x')=2*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' (show 0<x+1 by positivity) (show 0<x'+1 by positivity)
    hR hR' (Nat.cast_nonneg m)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<2*x by positivity) (show 0<2*x' by positivity)
    hz hz' (Nat.cast_nonneg t)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1032/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1032*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1032*i) (2*i*e) j=true) :
    Turn c m n t i (j-1032*i) e (j/1032) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1032:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1032*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (σ : Scheme) (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1032*k<y
  cap : y≤1032*l
  gain : Cut (fuel σ b u) (both σ b u a w l) (drift σ b u l)
    (1032*both σ b u a w l*47244) (k+1) (y-1032*k) (2064*k) (y/1032)
  bend : Turn (fuel σ b u) (both σ b u a w l) (drift σ b u l)
    (both σ b u a w l*hazard u) k (y-1032*k) e (y/1032)

theorem OfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : OfferF σ b u a w l e x y) (h₁ : OfferF σ b u a w l e x' y') :
    OfferF σ b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1032) (y'/1032)=blend θ y y'/1032 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1032*x) (y'-1032*x') = blend θ y y'-1032*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2064*x) (2064*x')=2064*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2064*x by positivity) (show 0<2064*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (σ : Scheme) (b u a w l e k y : ℕ) :=
  let m := both σ b u a w l
  let n := drift σ b u l
  decide (0<k ∧ 1032*k<y ∧ y≤1032*l) &&
    cutTest (fuel σ b u) m n (1032*m*47244) (k+1) (y-1032*k) (2064*k) y &&
    cutTest (fuel σ b u) m n (m*hazard u*y) (k+1) (y-1032*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF σ b u a w l e k j=true) :
    OfferF σ b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2064) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1032*k<y) (he : 0<e)
    (hc : Cut c m n (1032*m*47244) (k+1:ℚ) (y-1032*k) (2064*k) (y/1032))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1032*k) e (y/1032)) :
    SlashF c m n k (1032/max 47244 ((t:ℚ)*y/e)) (y/1032) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1032-k=(y-1032*k)/1032 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring

theorem OfferF.slope (he : 0<e) (h : OfferF σ b u a w l e k y) :
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1032=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1032/κ,y/1032,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]


open Tests
variable {μ τ : ℚ}
theorem SlashF.toll (hp : core b u) (hl : l<18000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (fuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ) :
    Deck.sharpened l k μ τ (cost σ b u a w) (cost σ b u (b-1) (u-2)) ≤
      1000000*((fuel σ b u:ℚ)+18) := by
  let x := (k:ℚ)+1
  let D := μ*(2*k)*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ (by positivity)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*cost σ b u a w ≤ 1000000*(both σ b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*cost σ b u (b-1) (u-2) ≤ 1000000*x*(drift σ b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both σ b u a w l:ℚ)+1000000*x*(drift σ b u l:ℚ))/(x*τ) =
      1000000*((both σ b u a w l:ℚ)/(x*τ)+(drift σ b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both σ b u a w l:ℚ)/(x*τ)+(drift σ b u l:ℚ)/τ+(both σ b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def SuitableF (σ : Scheme) (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*stride σ*(k+1) ∧ y<r+1 ∧ OfferF σ b u a w l e k y


end Aster71.Swell.Affine
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}

theorem OfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : OfferF σ b u a w l e i x) (h₁ : OfferF σ b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      OfferF σ b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.Affine
end
end TiltTurn

section TiltCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}


def pairTest (σ : Scheme) (b u a w l e i x j y : ℕ) :=
  (nodeTest σ b u a w l e i x && nodeTest σ b u a w l e j y) ||
  (nodeTestF σ b u a w l e i x && nodeTestF σ b u a w l e j y)

def chainMix (σ : Scheme) (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*stride σ)≤ i) &&
      (nodeTest σ b u a w l e i x || nodeTestF σ b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest σ b u a w l e i x j y &&
      chainMix σ b u a w l e j y xs

theorem march_mix (he : 0<e) (hk : k≤u*w/(6*stride σ))
    (h : chainMix σ b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer σ b u a w l e s z ∨ OfferF σ b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def Mixed (σ : Scheme) (b u a w l e q t r : ℕ) :=
  Suitable σ b u a w l e q t r ∨ SuitableF σ b u a w l e q t r

theorem bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainMix σ b u a w l e i x xs=true) :
    Mixed σ b u a w l e q t (march (q*t/(6*stride σ)) i x xs) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*stride σ := by unfold stride;split_ifs <;> decide
  have hx : q*t < 6*stride σ*(s+1) := by
    rw [Nat.mul_comm (6*stride σ)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

def pageMix (σ : Scheme) (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel σ b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && chainMix σ b u a w l e i x xs

end Aster71.Swell.Affine
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
variable {σ : Scheme}
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (σ : Scheme) (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤fuel σ b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<18000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix σ b u a w l e i x xs=true) :
    Basics σ b u a w l e ∧ chainMix σ b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

structure CardD (σ : Scheme) (b u a w z p r l e c : ℕ) : Prop extends Basics σ b u a w l e where
  rule : r=2 ∨ r=3
  supply : OrderedD b a w z p r → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
      ∀ t≤w,Mixed σ b u a w l e u t (f t)


def widen (d : ℕ) (xs : List Node) := xs.map fun v => (⟨d*v.step,v.level⟩ : Node)

theorem march_at_least (hs : chainMix σ b u a w l e i x xs=true) :
    x ≤ march t (d*i) x (widen d xs) := by
  induction xs generalizing i x with
  | nil => simp [widen,march]
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
    change x ≤ march t (d*i) x (⟨d*j,y⟩ :: widen d xs)
    rw [march]
    split
    · exact Nat.le_add_right .. 
    exact hs.1.1.2.trans (ih hs.2)

theorem stretch (hd : 0<d) (hs : chainMix σ b u a w l e i x xs=true) :
    march (t/d) i x xs ≤ march t (d*i) x (widen d xs) := by
  induction xs generalizing i x with
  | nil => simp [widen,march]
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hi,hx⟩,_⟩,hh⟩ := hs
    change march (t/d) i x (⟨j,y⟩ :: xs) ≤ march t (d*i) x (⟨d*j,y⟩ :: widen d xs)
    rw [march,march]
    by_cases hj : t≤d*j
    · have hq : t/d≤j := (Nat.div_le_div_right hj).trans (by rw [Nat.mul_div_cancel_left _ hd])
      rw [if_pos hj,if_pos hq]
      apply Nat.add_le_add_left
      rw [←Nat.mul_sub, Nat.le_div_iff_mul_le (Nat.mul_pos hd (by omega))]
      have ha := Nat.div_mul_le_self ((t/d-i)*(y-x)) (j-i)
      have hb : (t/d-i)*d≤t-d*i := by
        rw [Nat.sub_mul,Nat.mul_comm i d]
        exact Nat.sub_le_sub_right (Nat.div_mul_le_self t d) _
      calc
        _ = ((t/d-i)*(y-x)/(j-i)*(j-i))*d := by ring
        _ ≤ ((t/d-i)*(y-x))*d := Nat.mul_le_mul_right _ ha
        _ = (t/d-i)*d*(y-x) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hb
    rw [if_neg hj]
    split
    next ht =>
      apply le_trans _ (march_at_least hh)
      have he := Nat.sub_le_sub_right ht i
      have hq : (t/d-i)*(y-x)/(j-i) ≤ y-x :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ he)).trans (by rw [Nat.mul_div_cancel_left _ (by omega)])
      omega
    exact ih hh

theorem cardD {c₀ : ℕ} (h : pageMix σ b 6 a w l e i x xs=true)
    (hf₁ : fitD a w z p=true) (hf₂ : fitD (a-b) (w-6) (z-2) (p-r)=true)
    (hr : r=2 ∨ r=3) (hs : (planD b a w z p r cuts).full w 0 (stride σ*i) x
      (widen (stride σ) xs)=some c₀) (hcost : c₀≤c) :
    CardD σ b 6 a w z p r l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,hr,fun ho => ⟨fun t => march (6*t/(6*stride σ)) i x xs,?_,
    fun t ht => bdr_mix ha.positive le_rfl ht hc⟩⟩
  apply le_trans _ ((bankD (fitD_sound hf₁) hr (fitD_sound hf₂) hs ho).trans hcost)
  apply sum_le_sum
  intro t _
  apply Nat.mul_le_mul_left
  dsimp only [bdr]
  rw [show 6*t/(6*radius 6)=t by unfold radius;norm_num,
      Nat.mul_div_mul_left _ _ (by decide : 0<6)]
  exact stretch (by unfold stride;split_ifs <;> decide) hc
end Aster71.Swell.Affine
end
end TiltCard
end UnitAffineCard

section UnitLinearCrop
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.ClipLin
open Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def stripC (a w z r : ℕ) := (Contact.entries a w z).filter (fun x => Banner.tailLin x<r)

def tailBoxC (E : Type) [Field E] (a w z r : ℕ) :=
  restrictSupport E (↑(stripC a w z r) : Set Shape)

theorem strip_memC : x∈stripC a w z r ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤z ∧ Banner.tailLin x<r := by
  rw [stripC,mem_filter,entry,ord_eq]
  omega

theorem tail_memC : F∈tailBoxC E a w z r ↔ ∀ x∈F.support,x∈stripC a w z r :=
  mem_restrictSupport_iff E

theorem tail_monoC (a w z : ℕ) : Monotone (tailBoxC E a w z) := by
  intro r s hrs F hF
  refine tail_memC.mpr fun x hx => ?_
  obtain ⟨hx,hh,hz,ht⟩ := strip_memC.mp (tail_memC.mp hF x hx)
  exact strip_memC.mpr ⟨hx,hh,hz,ht.trans_le hrs⟩

theorem tail_iffC (hn : F≠0) : F∈tailBoxC E a w z r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ endWeight F≤z ∧ widthLin F<r := by
  rw [tail_memC]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight scaleLin y)
    refine ⟨Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).2.1,?_,?_⟩
    · exact Finset.sup_le fun x hx => (tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
    rw [widthLin,weightedTotalDegree,hg]
    exact (strip_memC.mp (h x hx)).2.2.2
  rintro ⟨ha,hw,hz,hr⟩ x hx
  exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hz),
    (highest scaleLin F _ hx).trans_lt hr⟩

instance tail_finite_spaceC : Module.Finite E (tailBoxC E a w z r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeC (E : Type) [Field E] (a w z r : ℕ) :
    finrank E (tailBoxC E a w z r)=(stripC a w z r).card := by
  rw [tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Aster71.ClipLin
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.ClipLin
open Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailC (H : MvPolynomial Coord E) (a w z r : ℕ) :=
  tailBoxC E (a-H.totalDegree) (w-idx H) (z-1) (r-widthLin H)

def tailViewC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z r : ℕ) :=
  (tailBoxC E a w z r).map φ.toLinearMap

instance view_finiteC : Module.Finite E (tailViewC φ a w z r) := by
  unfold tailViewC
  infer_instance

theorem tail_productC (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=1) (hz : 1≤z) :
    H*F ∈ tailBoxC E a w z r ↔ F ∈ residualTailC H a w z r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
    idx,widthLin,endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  simp only [idx,widthLin,endWeight] at ht hu ⊢
  omega

theorem tail_kernelC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=1) (hz : 1≤z)
    (r : ℕ) : tailBoxC E a w z r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailC H a w z r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxC E a w z r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productC hh hb hu ht hz).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productC hh hb hu ht hz).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=1) (hz : 1≤z)
    (r : ℕ) : finrank E (tailViewC φ a w z r)+(stripC (a-H.totalDegree) (w-idx H) (z-1) (r-widthLin H)).card =
      (stripC a w z r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxC E a w z r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz,inj_map_dim _ hx,
    residualTailC,tail_sizeC,tail_sizeC] at hg
  exact hg

end Aster71.ClipLin
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.ClipLin
open Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowC (a w z q t : ℕ) := (Contact.entries a w z).filter (fun x => Banner.tailLin x+q=t)

theorem row_splitC (a w z q t : ℕ) :
    (stripC a w z (t+1-q)).card=(stripC a w z (t-q)).card+(rowC a w z q t).card := by
  have he : stripC a w z (t+1-q)=stripC a w z (t-q) ∪ rowC a w z q t := by
    ext x
    by_cases hx : x ∈ Contact.entries a w z <;> simp [rowC,stripC,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z : ℕ) :
    Monotone (tailViewC φ a w z) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoC a w z hrs)

theorem view_startC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z : ℕ) :
    tailViewC φ a w z 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementC (a w z b u q t : ℕ) := (rowC a w z 0 t).card-(rowC (a-b) (w-u) (z-1) q t).card

theorem view_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=1) (hz : 1≤z) (t : ℕ) :
    finrank E (tailViewC φ a w z (t+1)) = finrank E (tailViewC φ a w z t)+
      incrementC a w z H.totalDegree (idx H) (widthLin H) t ∧
    (rowC (a-H.totalDegree) (w-idx H) (z-1) (widthLin H) t).card≤(rowC a w z 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoC φ a w z (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumC hp hh hb hu ht hz t
  have h₂ := tail_rank_sumC hp hh hb hu ht hz (t+1)
  have he := row_splitC a w z 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitC,he] at h₂
  unfold incrementC
  omega

def roofC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z t : ℕ) :=
  Banner.palette l (tailViewC φ a w z t)

theorem roof_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z : ℕ) :
    Monotone (roofC φ l a w z) := fun _ _ ht => palette_mono le_rfl (view_monoC φ a w z ht)

theorem roof_startC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z : ℕ) : roofC φ l a w z 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofC,view_startC] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteC : Module.Finite E (roofC φ l a w z t) := palette_finite

theorem roof_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=1) (hz : 1≤z) (l t : ℕ) :
    finrank E (roofC φ l a w z (t+1)) = finrank E (roofC φ l a w z t)+
      (l+1)*incrementC a w z H.totalDegree (idx H) (widthLin H) t := by
  rw [roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz t).1,mul_add]

end Aster71.ClipLin
end
end

noncomputable section
namespace Aster71.ClipLin
open Aster71.Clipped Aster71.Banner Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E L : Type} [Field k] [Field E] [Field L] [Algebra E L]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {P : Labels k} {a w z l t : ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem project_capC (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ rackC k l a w z) :
    Banner.project k φ P ∈ roofC φ l a w z (w+1) := by
  obtain ⟨hd,hf⟩ := in_rackC.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memC.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,hz⟩ := entry.mp (mem_box.mp (hf i) _ hx)
  exact strip_memC.mpr ⟨ha,hw,hz,by rw [tail_eqLin];rw [ord_eq] at hw;omega⟩

theorem widen_roof (φ : MvPolynomial Coord E →ₐ[E] L) :
    roofC φ l a w z t ≤ roofLin φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine tail_memLin.mpr fun x hx => ?_
  obtain ⟨hd,hw,_,ht⟩ := strip_memC.mp (tail_memC.mp hF _ hx)
  exact strip_memLin.mpr ⟨hd,hw,ht⟩


end Aster71.ClipLin
end

set_option autoImplicit false
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.ClipLinRows
open Aster71.LinearRows
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z : ℕ}

open Contact Biv Koala73.Geometry.Halyard71

def tails (w z t : ℕ) := (sheets w).filter (fun x => x.2.2.1≤z ∧ x.2.1+2*x.2.2.1=t)

theorem slices (a w z q t : ℕ) :
    (ClipLin.rowC a w z q t).card =
      if q≤t then ∑ x ∈ tails w z (t-q),(a+1-prefixDegree x) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq]
    let f (x : Shape) := if x 3≤z ∧ Banner.tailLin x+q=t then 1 else 0
    have he : (ClipLin.rowC a w z q t).card = ∑ x ∈ Contact.entries a w w,f x := by
      have hf : ClipLin.rowC a w z q t =
          (Contact.entries a w w).filter (fun x => x 3≤z ∧ Banner.tailLin x+q=t) := by
        ext x
        simp only [ClipLin.rowC,mem_filter,entry,ord_eq]
        constructor <;> intro h <;> omega
      rw [hf,card_filter]
    rw [he,tails,sum_filter]
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    simp_rw [f,Banner.tail_eqLin]
    change ∑ _ ∈ range (a+1-(b+c+d)),(if d≤z ∧ c+2*d+q=t then 1 else 0) =
      (if d≤z ∧ c+2*d=t-q then a+1-(b+c+d) else 0)
    simp [show (c+2*d+q=t)=(c+2*d=t-q) from propext (by omega)]
  · rw [ite_eq_right hq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx =>
      hq (by rw [←(mem_filter.mp hx).2];exact Nat.le_add_left ..)

theorem descending {f : ℕ → ℕ} (h : ∀ j<n,2*f j+2*j=k+(n-1)) :
    2*∑ j ∈ range n,f j = n*k := by
  have he : ∑ j ∈ range n,(2*f j+2*j) = ∑ _ ∈ range n,(k+(n-1)) :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑ j ∈ range n,j),
    sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
  exact Nat.add_right_cancel he


def bound (z t : ℕ) := min (t/2) z
theorem bound_le (z t : ℕ) : bound z t ≤ z := min_le_right _ _
theorem bound_mul (z t : ℕ) : 2*bound z t ≤ t := by
  unfold bound
  omega
theorem le_bound {d z t : ℕ} (h₀ : d≤z) (h₁ : 2*d≤t) : d≤bound z t := by
  unfold bound
  omega
def length (w z t : ℕ) := min (bound z t+1) (w+bound z t+1-2*t)
def rem (w z t : ℕ) := w+bound z t-2*t
def cut (z t : ℕ) := t-bound z t
def plot (w z t : ℕ) (x : Σ _ : ℕ, ℕ) : Cell :=
  (x.2,t-2*(bound z t-x.1),bound z t-x.1,rem w z t-x.1-x.2)
theorem tails_mem : (b,c,d,s) ∈ tails w z t ↔ b+2*c+3*d+s=w ∧ d≤z ∧ c+2*d=t := by
  rw [tails,mem_filter,sheet_mem]
theorem slices_sum (a w t : ℕ) :
    ∑ x ∈ tails w z t,(a+1-prefixDegree x) =
      ∑ i ∈ range (length w z t), ∑ j ∈ range (rem w z t-i+1),(a+1-(j+cut z t+i)) := by
  symm
  rw [sum_sigma']
  refine sum_bij' (fun x _ => plot w z t x) (fun y _ => ⟨bound z t-y.2.2.1,y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length,rem] at hij
    rw [plot,tails_mem]
    simp only [rem] at *
    have h₀ := bound_le z t
    have h₁ := bound_mul z t
    omega
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [mem_sigma,mem_range,length,rem]
    obtain ⟨h₀,h₁,h₂⟩ := h
    have h₃ := le_bound h₁ (by omega : 2*d≤t)
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length] at hij
    change (⟨bound z t-(bound z t-i),j⟩ : Σ _ : ℕ,ℕ)=⟨i,j⟩
    rw [show bound z t-(bound z t-i)=i by omega]
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [plot,rem,Prod.mk.injEq,true_and]
    obtain ⟨h₀,h₁,h₂⟩ := h
    have h₃ := le_bound h₁ (by omega : 2*d≤t)
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length] at hij
    change a+1-(j+cut z t+i)=a+1-(j+(t-2*(bound z t-i))+(bound z t-i))
    unfold cut
    have h₁ := bound_mul z t
    omega

def integrated (z h n : ℤ) :=
  6*n*(z+1)*h-3*(z+1+h)*n*(n-1)+n*(n-1)*(2*n-1)
def vol (a w z t : ℕ) :=
  (integrated (rem w z t) (2*(a-cut z t:ℕ)+2-(rem w z t:ℤ)) (length w z t)/12).toNat
theorem families (ha : w≤a) (hn : n≤length w z t) :
    12*((∑ i ∈ range n,∑ j ∈ range (rem w z t-i+1),(a+1-(j+cut z t+i)):ℕ):ℤ) =
      integrated (rem w z t) (2*(a-cut z t:ℕ)+2-(rem w z t:ℤ)) n := by
  induction n with
  | zero => simp [integrated]
  | succ n ih =>
    have hn' := hn
    unfold length at hn'
    have hm : rem w z t + cut z t ≤ a := by have hb := bound_mul z t; unfold rem cut; omega
    have hr : n≤rem w z t := by unfold rem;omega
    have hf : 2*∑ j ∈ range (rem w z t-n+1),(a+1-(j+cut z t+n)) =
        (rem w z t-n+1)*(2*(a-cut z t)+2-rem w z t-n) := by
      refine descending fun j hj => ?_
      omega
    have hg := congrArg (fun y : ℕ => (y:ℤ)) hf
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub hr,Nat.cast_sub (by omega : n≤2*(a-cut z t)+2-rem w z t),
      Nat.cast_sub (by omega : rem w z t≤2*(a-cut z t)+2)] at hg
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
    unfold integrated
    linear_combination 6*hg

theorem volume (ha : w≤a) (t : ℕ) :
    ∑ x ∈ tails w z t,(a+1-prefixDegree x)=vol a w z t := by
  rw [slices_sum,vol,←families ha le_rfl,Int.mul_ediv_cancel_left _ (by decide),Int.toNat_natCast]

def count (a w z b u q t : ℕ) :=
  vol a w z t-(if q≤t then vol (a-b) (w-u) (z-1) (t-q) else 0)

theorem count_eq (ha : w≤a) (ht : w-u≤a-b) (q t : ℕ) :
    ClipLin.incrementC a w z b u q t=count a w z b u q t := by
  rw [ClipLin.incrementC,slices,slices,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
    volume ht,count]
def plain (a w z t : ℕ) :=
  let y := rem w z t
  let n := length w z t
  let h := 2*(a-cut z t)+2
  n*(6*(y+1)*(h-y)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12

theorem plain_eq (ha : w ≤ a) (t : ℕ) : plain a w z t = vol a w z t := by
  let y := rem w z t
  let n := length w z t
  let h := 2*(a-cut z t)+2
  have hz : y ≤ h := by unfold h y rem cut bound;omega
  let L := 6*(y+1)*(h-y)+(n-1)*(2*n-1)
  let R := 3*(h+1)*(n-1)
  have hh : (2:ℤ)*(a-cut z t:ℕ)+2-(y:ℤ) = ↑(h-y) := by unfold h at *;omega
  have he : integrated y (↑(h-y:ℕ)) n = (↑(n*L):ℤ)-↑(n*R) := by
    unfold integrated L R
    by_cases hn : n = 0
    · simp [hn]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub hz,Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ 2*n by omega)]
    ring
  change n*(L-R)/12=(integrated y (2*(a-cut z t:ℕ)+2-(y:ℤ)) n/12).toNat
  rw [hh,he,Nat.mul_sub]
  omega

def simple (a w z b u q t : ℕ) :=
  plain a w z t - (if q ≤ t then plain (a-b) (w-u) (z-1) (t-q) else 0)

theorem simple_eq (ha : w≤a) (ht : w-u ≤ a-b) (q : ℕ) :
    simple a w z b u q = count a w z b u q := by
  funext t
  simp only [simple,count,plain_eq ha,plain_eq ht]

end Aster71.ClipLinRows
end
end

set_option autoImplicit false
noncomputable section
namespace Aster71.Bevel
variable {ξ χ : ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]
theorem extraClipLin (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 1) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 1 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      ClipLin.incrementC a w z H.totalDegree (Raw.index H) (widthLin (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roofLin φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤1 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := ClipLin.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (ClipLin.roof_startC φ l a w z) (ClipLin.roof_monoC φ l a w z)
    (fun _ => ClipLin.roof_finiteC) (fun t _ => hr t)
    (fun P hP => ClipLin.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,ClipLin.widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Aster71.Bevel
end

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.Swell.Affine.ClipLin
open Aster71.Swell.Affine
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z zc χ : ℕ} {xs : List Node}

def lane (χ : ℕ) : Scheme := ((if χ%2=1 then 31 else 30,0,false),false)
theorem cropRow (i x : ℕ) (xs : List Node) (a w z b u : ℕ) :
    rowSeries (ClipLinRows.simple a w z b u 3) w 5 9 0 i x xs =
    rowSeries (ClipLinRows.simple a w z b u 3) (min w ((w+z)/2)) 5 9 0 i x xs := by
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
  symm
  refine sum_subset (fun t ht => ?_) ?_
  · simp only [mem_Ico] at ht ⊢
    omega
  intro t ht hn
  simp only [mem_Ico] at ht hn
  have h₀ : w+ClipLinRows.bound z t+1-2*t = 0 := by have hb := ClipLinRows.bound_le z t; omega
  have hz : ClipLinRows.plain a w z t = 0 := by
    simp only [ClipLinRows.plain,ClipLinRows.length,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
  rw [ClipLinRows.simple,hz,Nat.zero_sub,zero_mul]

def lineChain (χ b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest (lane χ) b u a 0 l e i x || nodeTestF (lane χ) b u a 0 l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest (lane χ) b u a 0 l e i x j y &&
      lineChain χ b u a w l e j y xs

theorem line_march (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : lineChain χ b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer (lane χ) b u a 0 l e s z ∨ OfferF (lane χ) b u a 0 l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [lineChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [lineChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def MixedLin (χ b u a w l e t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), 3*t<4*(k+1) ∧ y<r+1 ∧ (Offer (lane χ) b u a w l e k y ∨ OfferF (lane χ) b u a w l e k y)

def linearPage (χ b u a w l e z i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel (lane χ) b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b ∧ LinearPermit b u a w z) && lineChain χ b u z w l e i x xs

theorem linearPage_basic (h : linearPage χ b u a w l e z i x xs=true) :
    Basics (lane χ) b u a w l e ∧ LinearPermit b u a w z ∧ lineChain χ b u z w l e i x xs=true := by
  rw [linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩

structure LineCardM (χ b u a w zc l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : ∃ z : ℕ, LinearPermit b u a w z ∧ ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Aster71.ClipLin.incrementC a w zc b u 3 t*r t)≤c ∧
      ∀ t≤w,MixedLin χ b u z 0 l e t (r t)

theorem lineCardM (h : linearPage χ b 6 a w l e z i x xs=true)
    (hs : rowSeries (ClipLinRows.simple a w zc b 6 3) (min w ((w+zc)/2)) 5 9 0 i x xs≤c) :
    LineCardM χ b 6 a w zc l e c := by
  obtain ⟨ha,hp,hc⟩ := linearPage_basic h
  refine ⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRow,ClipLinRows.simple_eq ha.large ha.residual,
      rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
    simp_rw [ClipLinRows.count_eq ha.large ha.residual]
    exact hs
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := line_march ha.positive hk hc
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩


end Aster71.Swell.Affine.ClipLin
end
end UnitLinearCrop

section UnitSlateord8_15
-- TiltOffer

set_option autoImplicit false

section TiltOffer
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def budget (b u : ℕ) := Tests.income b u - if 9≤b ∧ b≤14 ∧ u=6 then 160000000000000 else 0
def fuel (b u : ℕ) := budget b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 4

def cutTest (c m n t x y z r : ℕ) :=
  decide (1032*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1032) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1032*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1032*k<y
  cap : y≤1032*l
  gain : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1032*both b u a w l*47244) (k+1) (y-1032*k) y (y/1032)
  bend : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1032*both b u a w l*hazard u) (k+1) (y-1032*k) e (y/1032)

theorem Offer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : Offer b u a w l e x y) (h₁ : Offer b u a w l e x' y') :
    Offer b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1032) (y'/1032)=blend θ y y'/1032 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1032*x) (y'-1032*x') = blend θ y y'-1032*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hS,hD] at hr
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hS,hD,blend.self] at hr

end Aster71.Swell.Tilt
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (1032*k<y ∧ y≤1032*l) &&
    cutTest (fuel b u) m n (1032*m*47244) (k+1) (y-1032*k) y y &&
    cutTest (fuel b u) m n (1032*m*hazard u) (k+1) (y-1032*k) e y

theorem node_sound (he : 0<e) (h : nodeTest b u a w l e k j=true) :
    Offer b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound (Nat.succ_pos k) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound (Nat.succ_pos k) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_succ,Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*τ*(τ-k))<c

theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c m n (1032*m*47244) (k+1:ℚ) (y-1032*k) y (y/1032))
    (hd : Cut c m n (1032*m*t) (k+1:ℚ) (y-1032*k) e (y/1032)) :
    Slash c m n k (1032/max 47244 ((t:ℚ)*y/e)) (y/1032) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1032-k=(y-1032*k)/1032 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1032*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1032*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1032=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1032/κ,y/1032,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Aster71.Swell.Tilt
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*τ*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*x*(drift b u l:ℚ))/(x*τ) =
      1000000*((both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

end Aster71.Swell.Tilt
end
end

noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {x y : ℕ} {xs : List Node}

theorem Offer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : Offer b u a w l e i x) (h₁ : Offer b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      Offer b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.Tilt
end
end TiltOffer

section TiltTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- In the second regime, split y / (2*k*(y-1032*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1032/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Turn c m n t x y z R) (h₁ : Turn c m n t x' y' z' R') :
    Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hP : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hT : blend θ (2*x) (2*x')=2*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' (show 0<x+1 by positivity) (show 0<x'+1 by positivity)
    hR hR' (Nat.cast_nonneg m)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<2*x by positivity) (show 0<2*x' by positivity)
    hz hz' (Nat.cast_nonneg t)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1032/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1032*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1032*i) (2*i*e) j=true) :
    Turn c m n t i (j-1032*i) e (j/1032) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1032:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1032*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1032*k<y
  cap : y≤1032*l
  gain : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1032*both b u a w l*47244) (k+1) (y-1032*k) (2064*k) (y/1032)
  bend : Turn (fuel b u) (both b u a w l) (drift b u l)
    (both b u a w l*hazard u) k (y-1032*k) e (y/1032)

theorem OfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : OfferF b u a w l e x y) (h₁ : OfferF b u a w l e x' y') :
    OfferF b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1032) (y'/1032)=blend θ y y'/1032 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1032*x) (y'-1032*x') = blend θ y y'-1032*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2064*x) (2064*x')=2064*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2064*x by positivity) (show 0<2064*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (0<k ∧ 1032*k<y ∧ y≤1032*l) &&
    cutTest (fuel b u) m n (1032*m*47244) (k+1) (y-1032*k) (2064*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1032*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2064) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1032*k<y) (he : 0<e)
    (hc : Cut c m n (1032*m*47244) (k+1:ℚ) (y-1032*k) (2064*k) (y/1032))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1032*k) e (y/1032)) :
    SlashF c m n k (1032/max 47244 ((t:ℚ)*y/e)) (y/1032) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1032-k=(y-1032*k)/1032 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring

theorem OfferF.slope (he : 0<e) (h : OfferF b u a w l e k y) :
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1032=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1032/κ,y/1032,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]


open Tests
variable {μ τ : ℚ}
theorem SlashF.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*(2*k)*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ (by positivity)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*x*(drift b u l:ℚ))/(x*τ) =
      1000000*((both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def SuitableF (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ OfferF b u a w l e k y


end Aster71.Swell.Tilt
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}

theorem OfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : OfferF b u a w l e i x) (h₁ : OfferF b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      OfferF b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.Tilt
end
end TiltTurn

section TiltCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Tilt
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}


def pairTest (b u a w l e i x j y : ℕ) :=
  (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
  (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)

def chainMix (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest b u a w l e i x j y &&
      chainMix b u a w l e j y xs

theorem march_mix (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chainMix b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a w l e s z ∨ OfferF b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def Mixed (b u a w l e q t r : ℕ) :=
  Suitable b u a w l e q t r ∨ SuitableF b u a w l e q t r

theorem bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainMix b u a w l e i x xs=true) :
    Mixed b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

def pageMix (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && chainMix b u a w l e i x xs

end Aster71.Swell.Tilt
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Tilt
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤fuel b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<4000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

structure CardD (b u a w z p r l e c : ℕ) : Prop extends Basics b u a w l e where
  rule : r=2 ∨ r=3
  supply : OrderedD b a w z p r → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e u t (f t)

theorem cardD (h : pageMix b 6 a w l e i x xs=true)
    (hf₁ : fitD a w z p=true) (hf₂ : fitD (a-b) (w-6) (z-2) (p-r)=true)
    (hr : r=2 ∨ r=3) (hs : (planD b a w z p r cuts).full w 0 i x xs=some c) :
    CardD b 6 a w z p r l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  exact ⟨ha,hr,fun ho => ⟨bdr 6 6 i x xs,bankD (fitD_sound hf₁) hr (fitD_sound hf₂) hs ho,
    fun t ht => bdr_mix ha.positive le_rfl ht hc⟩⟩

end Aster71.Swell.Tilt
end
end TiltCard
end UnitSlateord8_15

section UnitPeakVariable7114
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
section
set_option autoImplicit false
namespace Aster71.Swell
open Bevel

def FlexiblePlanB (b u : ℕ) := ∀ h L g,h≤1032 → (131071+h)*b≤L →
    L≤(b+u)*178315 → g≤u →
    ∃ a w l d c,Card b u a w l d c ∧
      FundsB b u a w w w u u l d c g L h

theorem flexible_of_planB {b u : ℕ} (hp : PlanB b u) : FlexiblePlanB b u := by
  obtain ⟨a,w,l,d,c,p,hfund⟩ := hp
  intro h L g hh hd hL hg
  exact ⟨a,w,l,d,c,p,hfund h L g hh hd
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le (Nat.le_trans hL (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (Nat.zero_le g) hg⟩

def FlexibleCoverage (b u i j g₀ g₁ : ℕ) :=
    ∀ h L g,h≤1032 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
      ∃ a w l d c,Card b u a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem FlexibleCoverage.of_card {b u a w l d c i j g₀ g₁ : ℕ}
    (p : Card b u a w l d c) (h : Bevel.Coverage b u a w w w u u l d c i j g₀ g₁) :
    FlexibleCoverage b u i j g₀ g₁ :=
  fun h₀ L g hh hd hi hj hg hk => ⟨a,w,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩

theorem FlexibleCoverage.join {b u i j k g₀ g₁ : ℕ}
    (h₀ : FlexibleCoverage b u i j g₀ g₁) (h₁ : FlexibleCoverage b u j k g₀ g₁) :
    FlexibleCoverage b u i k g₀ g₁ := by
  intro h L g hh hd hi hk hg ht
  by_cases hj : L<j
  · exact h₀ h L g hh hd hi hj hg ht
  exact h₁ h L g hh hd (by omega) hk hg ht

theorem FlexibleCoverage.stack {b u i j g₀ g₁ g₂ : ℕ}
    (h₀ : FlexibleCoverage b u i j g₀ g₁) (h₁ : FlexibleCoverage b u i j (g₁+1) g₂) :
    FlexibleCoverage b u i j g₀ g₂ := by
  intro h L g hh hd hi hj hg ht
  by_cases hk : g≤g₁
  · exact h₀ h L g hh hd hi hj hg hk
  exact h₁ h L g hh hd hi hj (by omega) ht

theorem FlexibleCoverage.complete {b u : ℕ}
    (p : FlexibleCoverage b u (131071*b) ((b+u)*178324+1) 0 u) :
    FlexiblePlanB b u := by
  intro h L g hh hd hL hg
  exact p h L g hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le (Nat.le_trans hL (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (Nat.zero_le g) hg

end Aster71.Swell
end
end UnitPeakVariable7114

section UnitPeakHeight7114
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Swell Biv Contact Banner
variable {a b c d e g h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ g₀ g₁ g₂ i' M : ℕ}

theorem allowed_page (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤1032) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178315-(131071+h)≤j+178315-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

/-- Interpolate from the two extreme heights of a shorter band. -/
theorem limited_line (hh : h≤M) (hline : OnLine p q 0 h M) (hi : i=131071*b ∨ (131071+M)*b≤ i) :
    OnLine p q i (max i ((131071+h)*b)) (max i ((131071+M)*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (by omega : 131071≤(131071+M)))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤(131071+M) by omega)).trans hi
    rw [max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

theorem GoodB.limited (hm : M≤1032) (hs : allowed 131071 j m e)
    (hi : i=131071*b ∨ (131071+M)*b≤ i) (hj : max i ((131071+M)*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+M)*b)) M)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j M)
    (hh : h≤M) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hh₀ := (max_le hl hd)
  have hx := allowed_page hs (hh₀.trans hr) (hh.trans hm)
  have hy := allowed_page hs le_rfl (hh.trans hm)
  have hA := GoodB.linear hp (limited_line hh hq hi) hq
    (allowed_page hs (hl.trans hr) (by decide)) hx
    (allowed_page hs hj hm) h₀ h₁
  have hB := GoodB.linear hp (OnLine.fixed p q j) hq
    (allowed_page hs le_rfl (by decide)) hy
    (allowed_page hs le_rfl hm) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact GoodB.linear hp hr' (OnLine.fixed r s h) hx (allowed_page hs hr (hh.trans hm)) hy hA hB

def Ticket.limited (M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g₁
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁ ∧ (g₀=g₁ ∨ a-b+(w-u)≤L₀-L₁)) &&
  ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
  decide (d≤e ∧ (i=131071*b ∨ (131071+M)*b≤ i) ∧ max i ((131071+M)*b)≤j ∧
    e*(j+178315-131071)+j+131071*(a-b)≤m*178315) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+M)*b)) M &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j M &&
    ticketMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.limited_sound (x : Ticket) (hM₀ : M ≤ 1032) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.limited M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤M) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsB b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
  simp only [limited,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178315-(131071+h)≤j+178315-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,allowed_page ha hr (hh.trans hM₀),
    ticketMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.limited hM₀ ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def ShortCoverage (M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ : ℕ) :=
  ∀ h L g,M≤1032 → h≤M → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    FundsB b u a w z q₀ t₀ r₀ l d c g L h

def shortPack (M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.limited M b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
      shortPack M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem shortAgree {xs : List Ticket}
    (hx : shortPack M b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    ShortCoverage M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  induction xs generalizing i with
  | nil =>
    rw [shortPack,decide_eq_true_eq] at hx
    intro h L g hM hh hd hl hr hg hk
    omega
  | cons x xs ih =>
    rw [shortPack,Bool.and_eq_true] at hx
    intro h L g hM hh hd hl hr hg hk
    by_cases he : L≤x.top
    · exact x.limited_sound hM hg hk hx.1 hh hl he hd
    exact ih hx.2 h L g hM hh hd (by omega) hr hg hk

theorem ShortCoverage.join (h₀ : ShortCoverage M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
    (h₁ : ShortCoverage M b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁) :
    ShortCoverage M b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁ := by
  intro h L g hM hh hd hl hr hg hk
  rcases lt_or_ge L j with he|he
  · exact h₀ h L g hM hh hd hl he hg hk
  exact h₁ h L g hM hh hd he hr hg hk

theorem ShortCoverage.stack (h₀ : ShortCoverage M b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
    (h₁ : ShortCoverage M b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂) :
    ShortCoverage M b u a w z q₀ t₀ r₀ l d c i j g₀ g₂ := by
  intro h L g hM hh hd hl hr hg hk
  rcases le_or_gt g g₁ with he|he
  · exact h₀ h L g hM hh hd hl hr hg he
  exact h₁ h L g hM hh hd hl hr he hk


/-- The interpolation card is uniform in the height. The tickets need only
cover the interval ending at M. -/
def ShortPlan (M b u : ℕ) :=
  ∃ a w l d c, Card b u a w l d c ∧
    ShortCoverage M b u a w w w u u l d c (131071*b) ((b+u)*178324+1) 0 u

def AtHeight (b u h : ℕ) := ∀ L g, (131071+h)*b≤L → L≤(b+u)*178315 → g≤u →
    ∃ a w l d c, Card b u a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem ShortPlan.apply (p : ShortPlan M b u) (hm : M≤1032) (hh : h≤M) : AtHeight b u h := by
  obtain ⟨a,w,l,d,c,hc,hp⟩ := p
  intro L g hd hl hg
  exact ⟨a,w,l,d,c,hc,hp h L g hm hh hd
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le (Nat.le_trans hl (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (Nat.zero_le g) hg⟩

end Aster71.Bevel
end
end UnitPeakHeight7114
