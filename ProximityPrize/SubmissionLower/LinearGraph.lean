import ProximityPrize.SubmissionLower.BendGuard
import ProximityPrize.SubmissionLower.CroppedPages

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
    (T.card:ℚ) ≤ 562300000000000*e + a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)) := by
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
    hr hb hs hv' hh ha hshort h₁ hh'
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
    (T.card:ℚ) ≤ 562300000000000*A + discard b u := by
  subst u
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [discard,←hg.convert]
  exact (h.model hg.toRoom).graph_countC g.properties (g.jets_at h.inside)
    g.rates (h.unit g.toSetup hg) hs hv hv' ht hmix hy hw h.derivative hF h₁

end Full

end Aster71.Layers

namespace Aster71.Tests
open Layers Raw Census

theorem sixth_cost {b : ℕ} (hl : 5≤b) (hu : b≤15) :
    562300000000000*firstCost (↑(b-1:ℕ)) 4 + discard b 6 ≤ income b 6 := by
  have h : 562300000000000*180*(6*(b-1)*4^2)+fee b 6 b 6 ≤
      720*income b 6+562300000000000*180*(3*4^3) := by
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

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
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

theorem select6 (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : 90000000000≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<1000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.widthLin H*n<2*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+1) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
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
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum


end Aster71.Swell
end
end
