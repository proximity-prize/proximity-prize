import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.OrdinaryGrid
import ProximityPrize.SubmissionLower.LinearGraph
import ProximityPrize.SubmissionLower.Arc118

import ProximityPrize.SubmissionLower.MixedTotal
import ProximityPrize.SubmissionLower.BevelHalt
import ProximityPrize.SubmissionLower.GapRoll
set_option Elab.async false





set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option maxRecDepth 38000
set_option linter.style.longLine false
set_option autoImplicit false

namespace Aster71.Swell
open Finset
variable {a b c d e i l q u w x : ℕ} {xs : List Node}

/-- Count coefficients using the actual width. Charge a smaller root
multiplicity when a linear equation has full plane width seven. -/
structure Narrow (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q, 3≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.increment a w b u q t*r t)≤c ∧
      ∀ t≤w, Mixed b u a w l e (min 6 q) t (r t)

def narrowCheck (a w b u q i x c : ℕ) (xs : List Node) :=
  match (ordinaryPlan a w b u q).scaled w u (min 6 q) 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem narrowCard (hp : pageMix b u a w l e i x xs=true)
    (hb : b ≤ a) (hu : u ≤ w) (hd : u ≤ 3*b)
    (hc : ∀ q, 3 ≤ q → q ≤ u → narrowCheck a w b u q i x c xs=true) :
    Narrow b u a w l e c := by
  obtain ⟨ha,hc'⟩ := page_basic hp
  refine ⟨ha,fun q hq hk => ⟨bdr u (min 6 q) i x xs,?_,fun t ht =>
    bdr_mix ha.positive ((min_le_right ..).trans hk) ht hc'⟩⟩
  have he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩
  have hh := hc q hq hk
  unfold narrowCheck at hh
  split at hh
  · contradiction
  rename_i v hv
  rw [decide_eq_true_eq] at hh
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (ordinaryPlan_sound ha.large ha.residual hb hu hk he)
    (Nat.zero_le _) (by omega : 0<min 6 q) hv).trans hh

end Aster71.Swell

namespace Aster71.Bevel
open Swell

def PlanNarrow (b u : ℕ) :=
  ∃ a w l d c,Narrow b u a w l d c ∧ MapReady b u a w w w u u l d c


end Aster71.Bevel
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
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


/-- In a linear equation of index seven, reaching width seven forces
the top coefficient to depend on the second derivative. -/
theorem full_seven [CharP E 2130706433] (hw : Banner.width H=7)
    (htop : Clipped.endWeight H ≤ 1) : pderiv 2 (pderiv 3 H)≠0 := by
  intro hd
  have ht : Banner.width H ≤ 6 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Banner.tail x≤7 := (Koala73.Loom.highest Banner.scale H _ hx).trans hw.le
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag H _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    change Banner.tail x ≤ 6
    rw [Banner.tail_eq] at h₁ ⊢
    by_contra! h
    obtain ⟨y,rfl⟩ := lower_term (show 0<x 3 by omega)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne
      (show (2:Coord)≠3 by decide)] at h h₁ h₂
    obtain ⟨z,rfl⟩ := lower_term (show 0<y 2 by omega)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne
      (show (3:Coord)≠2 by decide)] at h h₁ h₂
    have hz : z 2 = 1 := by omega
    have hz' : z 3 = 0 := by omega
    have hh := congrArg (fun f : MvPolynomial Coord E => f.coeff z) hd
    have htwo : (2:E)≠0 := by
      have hh' : (↑(2:ℕ) : E) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff E 2130706433];decide
      simpa using hh'
    apply MvPolynomial.mem_support_iff.mp hx
    simpa [coeff_pderiv,Finsupp.single_apply,hz,hz',one_add_one_eq_two,htwo] using hh
  omega

theorem seven_axis (hp : Banner.principal φ H) (htop : Clipped.endWeight H≤1)
    (hn : φ (pderiv 3 H)≠0) : axis φ 3 ∈ roofField φ := by
  have he := (hp H).mpr (dvd_refl _)
  obtain ⟨ha,hb⟩ := split_linear htop
  have h₁ := floor_le (floor_active φ ha)
  have h₂ := floor_le (floor_active φ hb)
  rw [map_sub,map_mul,he,zero_sub] at h₂
  have hm := div_mem (neg_mem h₂) h₁
  rw [neg_neg,mul_div_cancel_left₀ _ hn] at hm
  exact hm

theorem seven_all (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) (htop : Clipped.endWeight H≤1) (z : Φ) : z∈roofField φ := by
  have hi (i : Coord) : axis φ i∈roofField φ := by
    by_cases h : i=3
    · subst i
      exact seven_axis hp htop hn
    exact floor_le (floor_axis φ (by omega))
  have hv (P : MvPolynomial Coord E) : φ P∈roofField φ := by
    induction P using MvPolynomial.induction_on with
    | C e => exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
    | add P Q hP hQ => rw [map_add];exact add_mem hP hQ
    | mul_X P i hP => rw [map_mul];exact mul_mem hP (hi i)
  obtain ⟨P,Q,hq,he⟩ := hφ z
  exact ((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)

theorem seven_multiplicity [CharP E 2130706433] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0) (hd : Follows φ H d₀ δ)
    (hw : Banner.width H=7) (htop : Clipped.endWeight H ≤ 1) :
    Multiplicity φ δ 2 := by
  obtain ⟨D,hD,hf⟩ := has_flow hd hn
  have hx : Transcendental (base φ 2) (axis φ 2) := axis_trans (independent hp hn) 2
  refine double (fun z hz ht h => ?_)
  have hh := polynomial_motion hx ht h (seven_all hp hφ hn htop z) hD.polynomial (hf z hz)
  rw [hD.next 2 (by decide)] at hh
  exact proper_pole hp (full_seven hw htop) hh

end Aster71.Plane
end
end
end

section
set_option linter.all false
set_option Elab.async false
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

theorem selectRegularSeven (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=7) (hm : Banner.width H=7 → Clipped.endWeight H≤1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : min 6 (Banner.width H)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hW : Banner.width H ≤ 7 := (Banner.width_bound H).trans (hh.index.le.trans h₇.le)
  rw [h₇,show radius 7=1 by decide] at hu
  obtain ⟨r,hv,hv'⟩ : ∃ r, Plane.Multiplicity φ δ r ∧ Banner.width H*n<6*r*(k+1) := by
    by_cases hw : Banner.width H=7
    · refine ⟨2,Plane.seven_multiplicity hφ hf hsep hd hw (hm hw),?_⟩
      rw [hw] at hu ⊢
      change 6*n<6*1*(k+1) at hu
      omega
    · rw [min_eq_right (by omega : Banner.width H≤6)] at hu
      exact ⟨1,Plane.single φ δ,hu⟩
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectFacetSeven (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=7) (hm : Banner.width H=7 → Clipped.endWeight H≤1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : min 6 (Banner.width H)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hW : Banner.width H ≤ 7 := (Banner.width_bound H).trans (hh.index.le.trans h₇.le)
  rw [h₇,show radius 7=1 by decide] at hu
  obtain ⟨r,hv,hv'⟩ : ∃ r, Plane.Multiplicity φ δ r ∧ Banner.width H*n<6*r*(k+1) := by
    by_cases hw : Banner.width H=7
    · refine ⟨2,Plane.seven_multiplicity hφ hf hsep hd hw (hm hw),?_⟩
      rw [hw] at hu ⊢
      change 6*n<6*1*(k+1) at hu
      omega
    · rw [min_eq_right (by omega : Banner.width H≤6)] at hu
      exact ⟨1,Plane.single φ δ,hu⟩
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectNarrow (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=7) (hm : Banner.width H=7 → Clipped.endWeight H≤1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (min 6 (Banner.width H)) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectRegularSeven hh g hn page.floor hp hr h₇ hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectFacetSeven hh g hn page.floor hp hr h₇ hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
end

section
set_option linter.all false
set_option autoImplicit false
/- AsterGraphLoad71 -/
section
/-! Reconstruction for either dimension on a singular invariant
component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

theorem graph_load_five_aux {c L C₀ : ℚ} (hv : 0 < v₀) (hv' : v₀ ≤ 5)
    (hl : 0 < L) (h₂ : m=1 ∨ m=2)
    (hC : L*((if v₀=1 then 1 else 2:ℕ):ℚ)^(m+1) ≤ C₀)
    (hc : 95000/2*(64000/2:ℚ)^m ≤ c) :
    ((5/4*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m / ((m+1:ℕ):ℚ)) *
      ((7*(m+1)+1:ℕ):ℚ)^(m+1) < c*C₀*((m+1).factorial:ℚ) := by
  have h0 : 0 ≤ 95000/2*(64000/2:ℚ)^m := by positivity
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
    (mul_le_mul hc hC (by positivity) (h0.trans hc)) (by positivity))
  rcases h₂ with rfl|rfl <;> interval_cases v₀ <;>
    norm_num [Nat.factorial] <;> linarith only [hl]

theorem graph_load_five (hb : PhysicalBase k d ι n)
    (g : Reconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
    (h : JetData f ι (ν Polynomial.X) d j₀ T 2 n)
    (hreg : ∀ z ∈ T,(G.motion d).Regular d (j₀ z))
    (hr : r.Valid b.d) (hx : G.Bounded s v₀) (hv : v₀ ≤ 5)
    (hB : B₀.S = four s) (hV : B₀.T = three v₀) (ha : 2*s ≤ B₀.a) (hb' : 2*v₀ ≤ B₀.b)
    (hG : G.eqn ∈ RingHom.ker φ) (hG' : ShortEq k G.law)
    (hs : ∀ z ∈ T,j₀ z ∈ MvPolynomial.zeroLocus E (RingHom.ker φ))
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ RingHom.ker φ →
      G.eqn ∈ I → (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1)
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
    (hx.index d) hw hx.pos hG hG' hcut hm (e:=5/4*L) (by change L<5/4*L;linarith)
    (a:=(5/4*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m / ((m+1:ℕ):ℚ))
    (by rw [mul_div_cancel₀ _ (by positivity)])
  apply hg.mass hp hm (by omega) _ hk
  · refine graph_load_five_aux hx.pos hv hl h₂ ?_ hc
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

/- AsterGraphBoard71 -/
section
/-! Two- and three-dimensional prices for the regular graph. -/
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

structure BoardFive (k : Type) [Field k] [Algebra (Polynomial k) E]
    {f : Family} (b : f.Basis) (ι : K →+* E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (T : Finset K) (n : ℕ) (r : Rate) (G : Graph E)
    (B : Box Coord) (s v : ℕ) (R : MvPolynomial Coord E) : Prop where
  physical : PhysicalBase k d ι n
  jet : JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
  rate : r.Valid b.d
  bounds : G.Bounded s v
  deg : s ≤ 19
  index : v ≤ 5
  horiz : B.S = four s
  vert : B.T = three v
  left : 2*s ≤ B.a
  right : 2*v ≤ B.b
  regular : ∀ z ∈ T,(G.motion d).Regular d (j z)
  sites : ∀ z ∈ T,j z ∈ zeroLocus E (Ideal.span {R})
  prime : G.Component R
  short : ShortEq k G.law

namespace BoardFive
variable (h : BoardFive k b ι d j₀ T n r G B₀ s v₀ R)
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
  have H := (G.motion d).onCurve h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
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
    (hch : (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ D)
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ D →
      G.eqn ∈ I → (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1) :
    Cap (load D U j₀ (fun _ => 1)) (m+1) (price r m*coeff (B₀.chart E) D (m+1)) := by
  have hG := hD (Ideal.mem_span_singleton.mpr h.prime.factor)
  have hJ := h.jet.sub hu (le_refl 2)
  have hr (z : K) (hz : z ∈ U) := h.regular z (hu hz)
  have hv : (G.motion d).differential d (G.motion d).D-
      (G.motion d).D*(G.motion d).R ∈ D := by
    rw [G.diff_denom,sub_right_comm,sub_self,zero_sub]
    exact D.neg_mem hG
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := hJ.assemble (M:=G.motion d) rfl hr h.rate h.length hp ht hs htan hv hch
  exact graph_load_five h.physical g hJ hr h.rate h.bounds h.index h.horiz h.vert h.left h.right
    hG h.short hs hcut hd hh (price_ge h.rate m)

theorem surface [CharP E 2130706433]
    (hf : (G.motion d).check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R}) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (price r 1) := by
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hs (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  by_cases ht : U.card ≤ 1
  · exact load_unit hd (le_trans (by exact_mod_cast ht) (one_le_price h.rate 1))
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
    simpa [price,U] using hh
  obtain ⟨htan,hch⟩ := h.bounds.test h.horiz h.vert h.deg (p:=2130706433) (by decide)
    hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz => h.regular z (hu hz)) hG hA
    ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
  apply hh
  apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
  intro I hi hi' hg hF
  exact prime_second h.prime.prime (h.prime.minimal I hi (fun e => hA (hi' e)) hg) hf hF

end BoardFive
end Graph
end Aster71
end
end

/- AsterGraphLimit71 -/
section
/-! A global sample bound for a linear regular graph. The remaining
coefficient is the ordinary Hilbert coefficient in the doubled tile. -/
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

namespace BoardFive
variable (h : BoardFive k b ι d j₀ T n r G B₀ s v₀ R)
include h

theorem dim_eq : dim (Ideal.span {R}) = 3 := by
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
    (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hd
  exact Nat.succ.inj hd

theorem volume [CharP E 2130706433] :
    Cap (load (Ideal.span {R}) T j₀ (fun _ => 1)) 3
      (price r 2 * coeff (B₀.chart E) (Ideal.span {R}) 3) := by
  have hp := Ideal.isPrime_span_singleton_of_prime h.prime.prime
  by_cases ht : T.card ≤ 1
  · exact load_unit h.dim_eq (le_trans (by exact_mod_cast ht) (one_le_price h.rate 2))
  by_cases hf : (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ Ideal.span {R}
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
  have hfee : Tariff B₀ s v₀ ((G.motion d).check d b ι (ν Polynomial.X) n r.x) (r.wt b.d) :=
    ⟨h.first.check _ _ _ _ h' h.length,h.second.check _ _ _ _ h' h.length⟩
  have hw : 18768 < r.x := by omega
  have hc := h.rate.charges.2.1
  generalize hδ : (18768:ℕ) = δ₁ at hw hc
  have hcheck := h.jet.check h.regular rfl b hδ hw.le h.length
  have hs : price r 1 * ((r.wt b.d:ℚ)/2) ≤ ↑(r.x-δ₁:ℕ)*price r 2 := by
    have h₀ : price r 2 = price r 1 * ((r.graph:ℚ)/2) := by unfold price;ring
    rw [h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
    apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_price h.rate 1))
    rw [←mul_div_assoc,←Nat.cast_mul]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw [mul_comm];omega))
      (by norm_num)
  exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (one_le_price h.rate 1)) (by decide)
    le_rfl hp h.dim_eq hf (hfee.allowed (by decide : 0<2) h.left h.right)
    (fun z hz => Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs

theorem count [CharP E 2130706433] :
    (T.card:ℚ) ≤ 565000000000000/8 * coeff (B₀.chart E) (Ideal.span {R}) 3 * 6 := by
  apply le_trans (cap_points (d:=3) (by simp) h.sites h.volume)
  rw [show Nat.factorial 3 = 6 by decide,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (price_max h.rate) (coeff_nonneg h.dim_eq.le)) (by norm_num)

end BoardFive
end Graph
end Aster71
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

open Census

theorem regular_count_five [CharP E 2130706433]
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hb : G.Bounded s v₀) (hs : s ≤ 19) (hv : v₀ ≤ 5)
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
  have hc : BoardFive k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R :=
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

theorem graph_countC_five [CharP E 2130706433]
    (hm : Model B₀ R y (v₀+2))
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hsc : B₀.Scene R T j₀ (fun _ => 1) a₀ c₀)
    (hs : s ≤ 17) (hv : 0 < v₀) (hv' : v₀ ≤ 5) (ht : Clipped.endWeight R ≤ 1) (hmix : pderiv 2 (pderiv 3 R)=0) (hy : y ≤ s+1) (hw : v₀ ≤ s)
    (hd : pderiv 3 R ≠ 0) (hshort : ShortEq k R)
    (h₁ : firstCost s v₀ ≤ e) :
    (T.card:ℚ) ≤ 565000000000000*e + a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)) := by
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
  have hg := Graph.regular_count_five hp (hj.sub (filter_subset _ _) le_rfl)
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
theorem graph_countC_five (g : Concrete k f y) (hF : ShortEq k H) (hu : u = v+2)
    (hs : m ≤ 17) (hv : 0 < v) (hv' : v ≤ 5) (ht : Clipped.endWeight H ≤ 1) (hmix : pderiv 2 (pderiv 3 H)=0) (hy : b ≤ m+1) (hw : v ≤ m)
    (h₁ : firstCost m v ≤ A) :
    (T.card:ℚ) ≤ 565000000000000*A + discard b u := by
  subst u
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [discard,←hg.convert]
  exact (h.model hg.toRoom).graph_countC_five g.properties (g.jets_at h.inside)
    g.rates (h.unit g.toSetup hg) hs hv hv' ht hmix hy hw h.derivative hF h₁

end Full

end Aster71.Layers

end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
noncomputable section

namespace Aster71.Tests
open Layers Raw Census

theorem priceSeventhGraph :
    565000000000000*firstCost 12 5 + discard 13 7 ≤ (202000000000000000 : ℚ) := by
  have h : 565000000000000*180*(6*12*5^2)+fee 13 7 13 7 ≤
      720*202000000000000000+565000000000000*180*(3*5^3) := by decide +kernel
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

theorem PrimeCase.close_seventh_graph (hh : PrimeCase fam y R H)
    (table : Concrete k fam y) (seed : Seed fam y R)
    (hi : Raw.index H = 7) (hb : H.totalDegree = 13)
    (hincome : 202000000000000000 ≤ income 13 7)
    (ht : Clipped.endWeight (toE H) ≤ 1)
    (hd : pderiv 2 (pderiv 3 (toE H)) = 0) : False := by
  have hf := hh.full.graph_countC_five table (hh.toAtom.short seed)
    (show Raw.index H=5+2 from hi) (show 12≤17 by decide)
    (by decide) (by decide) ht hd (by omega) (by decide)
    (show firstCost 12 5 ≤ firstCost 12 5 from le_rfl)
  rw [hi,hb] at hf
  apply hh.large.not_ge
  rw [hi,hb]
  have he : (202000000000000000:ℚ) ≤ ↑(income 13 7) := by exact_mod_cast hincome
  exact_mod_cast hf.trans (priceSeventhGraph.trans he)

end Aster71.Contact
end
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace Aster71.Swell.Affine
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z χ : ℕ} {xs : List Node}

structure CardWidthC (χ b u q a w z l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Clipped.incrementC a w z b u q t*r t)≤c ∧
      ∀ t≤w,Mixed (lane χ) b u a w l e q t (r t)

theorem cardWidthC (h : pageMix (lane χ) b u a w l e i x xs=true) (hq : 0<q) (hqu : q≤u) (hn : u≠5)
    (hf₁ : fitsTest a w z=true) (hf₂ : fitsTest (a-b) (w-u) (z-2)=true)
    (hs : rowSeries (countC a w z b u q) w u q 0 i x xs≤c) :
    CardWidthC χ b u q a w z l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,bdr u q i x xs,?_,?_⟩
  rw [rowSeries_eq _ hq (Nat.zero_le _),←range_eq_Ico] at hs
  rw [totalC_eq (fits_sound hf₁) (fits_sound hf₂),totalC,Contact.loop_eq]
  exact hs
  intro t ht
  simpa only [bdr,radius,if_neg hn,laneStride] using bdr_mix ha.positive hqu ht hc

end Aster71.Swell.Affine
end

namespace Aster71.Bevel
open Swell

def GapWidthC (b u q χ : ℕ) := ∃ a w z l d c, Affine.CardWidthC χ b u q a w z l d c ∧
  Tilt.MapReady b u a w z w 2 u l d c χ

end Aster71.Bevel

namespace Aster71.Bevel
open Swell

def FlexibleCropCoverage (b u q χ i j g₀ g₁ : ℕ) :=
  ∀ h L g, h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    ∃ a w z l d c, Affine.CardWidthC χ b u q a w z l d c ∧
      Tilt.FundsB b u a w z w 2 u l d c χ g L h

theorem FlexibleCropCoverage.of_card {b u q χ a w z l d c i j g₀ g₁ : ℕ}
    (p : Affine.CardWidthC χ b u q a w z l d c)
    (h : Tilt.Coverage b u a w z w 2 u l d c χ i j g₀ g₁) :
    FlexibleCropCoverage b u q χ i j g₀ g₁ :=
  fun h₀ L g hh hd hi hj hg hk => ⟨a,w,z,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩

theorem FlexibleCropCoverage.join {b u q χ i j k g₀ g₁ : ℕ}
    (h₀ : FlexibleCropCoverage b u q χ i j g₀ g₁)
    (h₁ : FlexibleCropCoverage b u q χ j k g₀ g₁) : FlexibleCropCoverage b u q χ i k g₀ g₁ := by
  intro h L g hh hd hi hk hg ht
  by_cases hj : L<j
  · exact h₀ h L g hh hd hi hj hg ht
  exact h₁ h L g hh hd (by omega) hk hg ht

theorem FlexibleCropCoverage.stack {b u q χ i j g₀ g₁ g₂ : ℕ}
    (h₀ : FlexibleCropCoverage b u q χ i j g₀ g₁)
    (h₁ : FlexibleCropCoverage b u q χ i j (g₁+1) g₂) : FlexibleCropCoverage b u q χ i j g₀ g₂ := by
  intro h L g hh hd hi hj hg ht
  by_cases hk : g≤g₁
  · exact h₀ h L g hh hd hi hj hg hk
  exact h₁ h L g hh hd hi hj (by omega) ht

def FlexibleCrop (b u q χ : ℕ) := FlexibleCropCoverage b u q χ (131071*b) ((b+u)*178344+1) 0 u

theorem FlexibleCrop.of_fixed {b u q χ : ℕ} (p : GapWidthC b u q χ) : FlexibleCrop b u q χ := by
  obtain ⟨a,w,z,l,d,c,card,funding⟩ := p
  exact FlexibleCropCoverage.of_card card funding

end Aster71.Bevel

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
theorem Trace.gapWidthCrop {q χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h1007 : D.natDegree ≤ 1007) (hq : Banner.width (toE H)=q) (htop : Clipped.endWeight H = 2)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hbig : Raw.index H=6 → 12≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapWidthC H.totalDegree (Raw.index H) q χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := Nat.add_le_add_left h1007 131071
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le (by omega) τ.fits).le
  obtain ⟨a,w,z₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := Bevel.Tilt.choose_funds hfund
    h1007 (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  obtain ⟨r,hr,hs⟩ := p.supply
  have hr' : ∑ t ∈ range (w+1), Clipped.incrementC a w z₀ H.totalDegree (Raw.index H) (Banner.width (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraCrop hh.toAtom τ.positive htop (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS' (by omega)) hφ hF hr'
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectBExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (by rw [hq]; exact hs n hn) (by omega) he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.gapFlexibleWidthCrop {q χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h1007 : D.natDegree ≤ 1007) (hq : Banner.width (toE H)=q) (htop : Clipped.endWeight H = 2)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hbig : Raw.index H=6 → 12≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.FlexibleCrop H.totalDegree (Raw.index H) q χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := Nat.add_le_add_left h1007 131071
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le (by omega) τ.fits).le
  have ⟨hlo,hhi⟩ := slope_range H
  have hlow := altitude_degree d hh.prime.ne_zero
  obtain ⟨a,w,z₀,l,d₀,c,p,L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) h1007 hlow
      ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hlow)
      (Nat.lt_succ_of_le hL) (Nat.zero_le _) (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  obtain ⟨r,hr,hs⟩ := p.supply
  have hr' : ∑ t ∈ range (w+1), Clipped.incrementC a w z₀ H.totalDegree (Raw.index H) (Banner.width (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraCrop hh.toAtom τ.positive htop (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS' (by omega)) hφ hF hr'
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectBExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (by rw [hq]; exact hs n hn) (by omega) he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end

set_option linter.all false
set_option autoImplicit false
namespace Aster71.Swell
open Finset
variable {a b c d e i l q u w x : ℕ} {xs : List Node}

/-- Count coefficients using the actual width. Charge a smaller root
multiplicity when a linear equation has full plane width seven. -/
structure NarrowFour (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q, 3≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.increment a w b u q t*r t)≤c ∧
      ∀ t≤w, Mixed b u a w l e (min 4 q) t (r t)

def narrowFourCheck (a w b u q i x c : ℕ) (xs : List Node) :=
  match (ordinaryPlan a w b u q).scaled w u (min 4 q) 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem narrowFourCard (hp : pageMix b u a w l e i x xs=true)
    (hb : b ≤ a) (hu : u ≤ w) (hd : u ≤ 3*b)
    (hc : ∀ q, 3 ≤ q → q ≤ u → narrowFourCheck a w b u q i x c xs=true) :
    NarrowFour b u a w l e c := by
  obtain ⟨ha,hc'⟩ := page_basic hp
  refine ⟨ha,fun q hq hk => ⟨bdr u (min 4 q) i x xs,?_,fun t ht =>
    bdr_mix ha.positive ((min_le_right ..).trans hk) ht hc'⟩⟩
  have he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩
  have hh := hc q hq hk
  unfold narrowFourCheck at hh
  split at hh
  · contradiction
  rename_i v hv
  rw [decide_eq_true_eq] at hh
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (ordinaryPlan_sound ha.large ha.residual hb hu hk he)
    (Nat.zero_le _) (by omega : 0<min 4 q) hv).trans hh

end Aster71.Swell

namespace Aster71.Swell
open Bevel

def FlexiblePlanNarrowFour (b u : ℕ) := ∀ h L g,h≤1007 → (131071+h)*b≤L →
    L≤(b+u)*178344 → g≤u →
    ∃ a w l d c,NarrowFour b u a w l d c ∧
      FundsB b u a w w w u u l d c g L h

def FlexibleNarrowFourCoverage (b u i j g₀ g₁ : ℕ) :=
    ∀ h L g,h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
      ∃ a w l d c,NarrowFour b u a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem FlexibleNarrowFourCoverage.of_card {b u a w l d c i j g₀ g₁ : ℕ}
    (p : NarrowFour b u a w l d c) (h : Bevel.Coverage b u a w w w u u l d c i j g₀ g₁) :
    FlexibleNarrowFourCoverage b u i j g₀ g₁ :=
  fun h₀ L g hh hd hi hj hg hk => ⟨a,w,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩

theorem FlexibleNarrowFourCoverage.join {b u i j k g₀ g₁ : ℕ}
    (h₀ : FlexibleNarrowFourCoverage b u i j g₀ g₁) (h₁ : FlexibleNarrowFourCoverage b u j k g₀ g₁) :
    FlexibleNarrowFourCoverage b u i k g₀ g₁ := by
  intro h L g hh hd hi hk hg ht
  by_cases hj : L<j
  · exact h₀ h L g hh hd hi hj hg ht
  exact h₁ h L g hh hd (by omega) hk hg ht

theorem FlexibleNarrowFourCoverage.stack {b u i j g₀ g₁ g₂ : ℕ}
    (h₀ : FlexibleNarrowFourCoverage b u i j g₀ g₁) (h₁ : FlexibleNarrowFourCoverage b u i j (g₁+1) g₂) :
    FlexibleNarrowFourCoverage b u i j g₀ g₂ := by
  intro h L g hh hd hi hj hg ht
  by_cases hk : g≤g₁
  · exact h₀ h L g hh hd hi hj hg hk
  exact h₁ h L g hh hd hi hj (by omega) ht

theorem FlexibleNarrowFourCoverage.complete {b u : ℕ}
    (p : FlexibleNarrowFourCoverage b u (131071*b) ((b+u)*178344+1) 0 u) :
    FlexiblePlanNarrowFour b u := by
  intro h L g hh hd hL hg
  exact p h L g hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg

end Aster71.Swell
set_option linter.all false
set_option Elab.async false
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

theorem selectRegularFour (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=6 ∨ u₁=7) (htop : Clipped.endWeight H≤1) (hmix : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : min 4 (Banner.width H)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hW : Banner.width H ≤ 7 := (Banner.width_bound H).trans (hh.index.le.trans (by omega))
  have hRadius : radius u₁=1 := by rcases h₇ with rfl|rfl <;> decide
  rw [hRadius] at hu
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hmix
  have hv' : Banner.width H*n<6*2*(k+1) := by
    by_cases hhW : Banner.width H≤4
    · rw [min_eq_right hhW] at hu
      omega
    · rw [min_eq_left (by omega : 4≤Banner.width H)] at hu
      exact (Nat.mul_le_mul_right n hW).trans_lt (by omega)
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectFacetFour (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=6 ∨ u₁=7) (htop : Clipped.endWeight H≤1) (hmix : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : min 4 (Banner.width H)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hW : Banner.width H ≤ 7 := (Banner.width_bound H).trans (hh.index.le.trans (by omega))
  have hRadius : radius u₁=1 := by rcases h₇ with rfl|rfl <;> decide
  rw [hRadius] at hu
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hmix
  have hv' : Banner.width H*n<6*2*(k+1) := by
    by_cases hhW : Banner.width H≤4
    · rw [min_eq_right hhW] at hu
      omega
    · rw [min_eq_left (by omega : 4≤Banner.width H)] at hu
      exact (Nat.mul_le_mul_right n hW).trans_lt (by omega)
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectNarrowFour (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=6 ∨ u₁=7) (htop : Clipped.endWeight H≤1) (hmix : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (min 4 (Banner.width H)) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectRegularFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectFacetFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
set_option linter.all false
set_option Elab.async false
section SeventhHalt
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

theorem Trace.haltFlexibleNarrowFour (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h₇ : Raw.index H=6 ∨ Raw.index H=7)
    (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (h1007 : D.natDegree ≤ 1007)
    (hp : FlexiblePlanNarrowFour H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le (hd.trans (by decide)) τ.fits).le
  have ⟨hlo,hhi⟩ := slope_range H
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) h1007
      (altitude_degree d hh.prime.ne_zero) hL (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (Plane.partial_width hh.full.derivative) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact rejectNarrowFour hh.full table hh.large hh.band (hh.toAtom.short g.seed) h₇ htop hmix hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) (h1007.trans (by decide)) he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
end SeventhHalt

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
noncomputable section

namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP E 2130706433] [Infinite E]
  {fam : Family} {y : K → Coord → E} {R H : Form k} {b : ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

theorem PrimeCase.close_seventh_graph_at (hh : PrimeCase fam y R H)
    (table : Concrete k fam y) (seed : Seed fam y R)
    (hi : Raw.index H = 7) (hb : H.totalDegree = b) (hl : 6≤b) (hu : b≤18)
    (hprice : 565000000000000*firstCost (↑(b-1:ℕ)) 5 + discard b 7 ≤ (income b 7:ℚ))
    (ht : Clipped.endWeight (toE H) ≤ 1)
    (hd : pderiv 2 (pderiv 3 (toE H)) = 0) : False := by
  have hf := hh.full.graph_countC_five table (hh.toAtom.short seed)
    (show Raw.index H=5+2 from hi) (show b-1≤17 by omega)
    (by decide) (by decide) ht hd (by omega) (by omega : 5≤b-1)
    (show firstCost (↑(b-1:ℕ)) 5 ≤ firstCost (↑(b-1:ℕ)) 5 from le_rfl)
  rw [hi,hb] at hf
  apply hh.large.not_ge
  rw [hi,hb]
  exact_mod_cast hf.trans hprice

end Aster71.Contact
end
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
theorem Trace.seventhIndexDispatch (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H = 7) (hb : H.totalDegree = b)
    (hbl : 8≤b) (hbu : b≤18)
    (hh1007 : D.natDegree ≤ 1007) (hGate : floorCash 7 ≤ cash b 7)
    (hPrice : 565000000000000*firstCost (↑(b-1:ℕ)) 5 + discard b 7 ≤ (income b 7:ℚ))
    (pLinear : FlexiblePlanNarrowFour b 7)
    (p6 : ∀ χ, χ=32 ∨ χ=33 → FlexibleCrop b 7 6 χ)
    (p7 : Banner.width (toE H)=7 → Clipped.endWeight H=2 → False) : False := by
  have hU : Banner.width (toE H) ≤ 7 := (Banner.width_bound _).trans (hh.full.index.le.trans hi.le)
  have hEnd : Clipped.endWeight (toE H) ≤ 2 := by
    rw [Clipped.base_top]
    refine Finset.sup_le fun x hx => ?_
    have hw : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw [hi,Contact.ord_eq] at hw
    rw [Clipped.tag_eq]
    omega
  by_cases hLin : Clipped.endWeight (toE H) ≤ 1
  · by_cases hMix : pderiv 2 (pderiv 3 (toE H)) = 0
    · obtain ⟨table⟩ := g.table
      exact hh.close_seventh_graph_at table g.seed hi hb (by omega) hbu hPrice hLin hMix
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inr hi) hLin hMix (by omega)
      (by rw [hi,hb];exact pLinear)
  have hEndEq : Clipped.endWeight (toE H)=2 := by omega
  have hN : toE H≠0 := by
    intro h
    rw [h] at hEndEq
    simp [Clipped.endWeight,weightedTotalDegree] at hEndEq
  obtain ⟨x,hx,hTop⟩ := (toE H).support.exists_mem_eq_sup (support_nonempty.mpr hN)
    (Finsupp.weight Clipped.tag)
  change Clipped.endWeight (toE H)=Finsupp.weight Clipped.tag x at hTop
  rw [hEndEq,Clipped.tag_eq] at hTop
  have hx' : Banner.tail x ≤ Banner.width (toE H) := Finset.le_sup (f:=Finsupp.weight Banner.scale) hx
  rw [Banner.tail_eq] at hx'
  have hEndRaw : Clipped.endWeight H=2 := (Clipped.base_top H).symm.trans hEndEq
  by_cases hW : Banner.width (toE H)=7
  · exact p7 hW hEndRaw
  have hq : Banner.width (toE H)=6 := by omega
  obtain ⟨χ,hχ,hinc,hg⟩ := τ.split_labels g hh (Or.inr hi)
  refine τ.gapFlexibleWidthCrop g hh (by omega) hh1007 hq hEndRaw
    (Or.inr hi) (by omega) (by omega) (by simpa only [hi,hb] using hGate) hχ hinc hg ?_
  rw [hi,hb]
  exact p6 _ (by omega)

end Aster71.Swell
end
end

section
set_option autoImplicit false
set_option linter.all false
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000
noncomputable section
namespace Aster71.Swell
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {R H : Form k}
  {D : Polynomial k} {S : Axis k}
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel

theorem Trace.indexSix17 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H=6) (hb : H.totalDegree=17)
    (hGate : floorCash 6≤cash 17 6) (hIncome : 200000000000000000 ≤ income 17 6)
    (pLinear : FlexiblePlanNarrowFour 17 6)
    (pCrop : ∀ χ, χ=30 ∨ χ=31 → FlexibleCrop 17 6 6 χ) : False := by
  have hEnd : Clipped.endWeight H ≤ 2 := by
    refine Finset.sup_le fun x hx => ?_
    have ho : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw [hi,Contact.ord_eq] at ho
    rw [Clipped.tag_eq]
    omega
  by_cases hLin : Clipped.endWeight (toE H)≤1
  · by_cases hMix : pderiv 2 (pderiv 3 (toE H))=0
    · obtain ⟨table⟩ := g.table
      have hf := hh.full.graph_countC table (hh.toAtom.short g.seed)
        (show Raw.index H=4+2 from hi) (show 16≤17 by decide)
        (by decide) (by decide) hLin hMix (by omega) (by decide)
        (show firstCost 16 4 ≤ firstCost 16 4 from le_rfl)
      have hCap : 565000000000000*firstCost 16 4 + discard 17 6≤(200000000000000000:ℚ) := by
        have h : 565000000000000*180*(6*16*4^2)+Tests.fee 17 6 17 6 ≤
            720*200000000000000000+565000000000000*180*(3*4^3) := by decide +kernel
        have hc := graph_cleared h
        push_cast at hc
        unfold firstCost
        norm_num at hc ⊢
        exact hc
      rw [hi,hb] at hf
      apply hh.large.not_ge
      rw [hi,hb]
      have hI : (200000000000000000:ℚ) ≤ (income 17 6:ℚ) := by exact_mod_cast hIncome
      exact_mod_cast hf.trans (hCap.trans hI)
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inl hi) hLin hMix τ.short
      (by rw [hi,hb];exact pLinear)
  have hTop : Clipped.endWeight H=2 := by rw [Clipped.base_top] at hLin; omega
  have hTopE : Clipped.endWeight (toE H)=2 := (Clipped.base_top H).trans hTop
  have hN : toE H≠0 := by
    intro h
    rw [h] at hTopE
    simp [Clipped.endWeight,weightedTotalDegree] at hTopE
  obtain ⟨x,hx,hMax⟩ := (toE H).support.exists_mem_eq_sup (support_nonempty.mpr hN)
    (Finsupp.weight Clipped.tag)
  change Clipped.endWeight (toE H)=Finsupp.weight Clipped.tag x at hMax
  rw [hTopE,Clipped.tag_eq] at hMax
  have hx' : Banner.tail x≤Banner.width (toE H) := Finset.le_sup (f:=Finsupp.weight Banner.scale) hx
  rw [Banner.tail_eq] at hx'
  have hUp : Banner.width (toE H)≤6 := (Banner.width_bound _).trans (hh.full.index.le.trans hi.le)
  obtain ⟨χ,hχ,hInc,hg⟩ := τ.split_labels g hh (Or.inl hi)
  refine τ.gapFlexibleWidthCrop g hh (by omega) τ.short (by omega : Banner.width (toE H)=6) hTop
    (Or.inl hi) (by omega) (by omega) (by simpa only [hi,hb] using hGate) hχ hInc hg ?_
  rw [hi,hb]
  exact pCrop _ (by omega)

end Aster71.Swell
end
end
end

section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a w z b u l e c i x χ : ℕ} {xs : List Node}

private theorem cropOrder (hb : 2≤b) (hba : b≤a) (hu : 6≤u) (huw : u≤w)
    (hz : 2≤z) (t : ℕ) :
    (Clipped.rowC (a-b) (w-u) (z-2) 6 t).card≤(Clipped.rowC a w z 0 t).card := by
  refine card_le_card_of_injOn (Trim.add3 2) ?_ (fun p _ q _ h => add_right_cancel h)
  intro p hp
  rw [Finset.mem_coe,Clipped.rowC,mem_filter,Contact.entry] at hp ⊢
  rw [Trim.add3_degree,Trim.add3_order,Trim.slot3,row_bump]
  omega

private def cropEval (a w z q t : ℕ) : ℤ :=
  plainEval a w q t-plainEval (a-(z+1)) (w-3*(z+1)) (q+3*(z+1)) t

private theorem cropEval_eq (h : Clipped.Fits a w z) (q t : ℕ) :
    cropEval a w z q t=6*((Clipped.rowC a w z q t).card:ℤ) := by
  rw [cropEval,plainEval_eq h.tall,plainEval_eq h.small,row_size h]
  push_cast
  ring

private def cropSlice (w z q i j : ℕ) :=
  ordinarySlice w q i j && ordinarySlice (w-3*(z+1)) (q+3*(z+1)) i j

private theorem cropEval_series (h : Clipped.Fits a w z) {q i j : ℕ}
    (hs : cropSlice w z q i j=true) : Series (cropEval a w z q) 6 i j := by
  rw [cropSlice,Bool.and_eq_true] at hs
  exact (ordinary_eval_series h.tall hs.1).sub (ordinary_eval_series h.small hs.2)

def cropFastPlan (a w z b u : ℕ) : RowPlan where
  eval := fun t => cropEval a w z 0 t-cropEval (a-b) (w-u) (z-2) 6 t
  stride := 6
  valid := fun i j => cropSlice w z 0 i j && cropSlice (w-u) (z-2) 6 i j
  breaks := [6,3*(z+1),6+(w-u)+1,w+1]

theorem cropFastPlan_sound (hf : Clipped.Fits a w z) (hr : Clipped.Fits (a-b) (w-u) (z-2))
    (hb : 2≤b) (hba : b≤a) (hu : 6≤u) (huw : u≤w) (hz : 2≤z) :
    (cropFastPlan a w z b u).Sound (Clipped.incrementC a w z b u 6) := by
  refine ⟨by change 0<6; decide,?_,?_⟩
  · intro t
    simp only [cropFastPlan,Clipped.incrementC,cropEval_eq hf,cropEval_eq hr,
      Nat.cast_sub (cropOrder hb hba hu huw hz t),mul_sub]
  intro i j hh
  simp only [cropFastPlan,Bool.and_eq_true] at hh ⊢
  exact (cropEval_series hf hh.1).sub (cropEval_series hr hh.2)

namespace Affine
open Banner

theorem cardWidthFast (h : pageMix (lane χ) b u a w l e i x xs=true)
    (hb : 2≤b) (hba : b≤a) (hu : 6≤u) (huw : u≤w) (hz : 2≤z)
    (hf : fitsTest a w z=true) (hr : fitsTest (a-b) (w-u) (z-2)=true)
    (hs : withinCardCost c ((cropFastPlan a w z b u).scaled w u 6 0 i x xs)=true) :
    CardWidthC χ b u 6 a w z l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  obtain ⟨v,hv,hv'⟩ := withinCardCost_sound hs
  refine ⟨ha,bdr u 6 i x xs,?_,?_⟩
  · rw [range_eq_Ico]
    apply (RowPlan.scaled_sound (cropFastPlan_sound (fits_sound hf) (fits_sound hr)
      hb hba hu huw hz) (Nat.zero_le _) (by decide : 0<6) hv).trans hv'
  intro t hw
  simpa only [bdr,radius,if_neg (by omega : u≠5),laneStride] using bdr_mix ha.positive hu hw hc

end Affine
end Aster71.Swell
end

section
set_option linter.all false
set_option maxHeartbeats 14000000
set_option maxRecDepth 38000
namespace Aster71.Bevel
open Swell
private def ns_narrow6_17 : List Node := [⟨1,3166321⟩,⟨241,3286658⟩,⟨483,3286658⟩,⟨725,3286658⟩,⟨967,3330028⟩,⟨1209,3404936⟩,⟨1451,3495527⟩,⟨1693,3600619⟩,⟨1934,3718465⟩,⟨2176,3848824⟩,⟨2418,3990047⟩,⟨2660,4141014⟩,⟨2902,4300689⟩,⟨3144,4468127⟩,⟨3386,4642475⟩,⟨3628,4822973⟩,⟨3869,5008165⟩,⟨4111,5198991⟩,⟨4353,5394167⟩,⟨4595,5593230⟩,⟨4837,5795770⟩,⟨5079,6001429⟩,⟨5321,6209891⟩,⟨5562,6420002⟩,⟨5804,6633261⟩,⟨6046,6848584⟩,⟨6288,7065779⟩,⟨6530,7284676⟩,⟨6772,7505123⟩,⟨7014,7726986⟩,⟨7256,7950145⟩,⟨7497,8173562⟩,⟨7739,8398996⟩,⟨7981,8625434⟩,⟨8223,8852799⟩,⟨8465,9081021⟩,⟨8707,9310034⟩,⟨8949,9539783⟩,⟨9190,9769261⟩,⟨9432,10000324⟩,⟨9674,10231979⟩,⟨9916,10464185⟩,⟨10158,10696907⟩,⟨10400,10930110⟩,⟨10642,11163766⟩,⟨10884,11397845⟩,⟨11125,11631352⟩,⟨11367,11866202⟩,⟨11609,12101403⟩,⟨11851,12336937⟩,⟨12093,12572783⟩,⟨12335,12808925⟩,⟨12577,13045347⟩,⟨12818,13281055⟩,⟨13060,13517990⟩,⟨13302,13755163⟩,⟨13544,13997464⟩,⟨13786,14241053⟩,⟨14028,14484645⟩,⟨14270,14728241⟩,⟨14512,14971841⟩,⟨21769,22277819⟩]
private theorem card_narrow6_17 : NarrowFour 17 6 47005 21769 229914 584 99689318600722534337 := by
  have hp : pageMix 17 6 47005 21769 229914 584 0 3165829 ns_narrow6_17=true := by decide +kernel
  refine narrowFourCard hp (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_narrow6_17_0_0_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 0 0 :=
  agree (xs:=[⟨45237,821,2275049,158570290986174558,7474⟩]) (by decide +kernel)
private theorem cov_narrow6_17_0_1_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 1 1 :=
  agree (xs:=[⟨45224,820,2275049,158606995758458448,7600⟩]) (by decide +kernel)
private theorem cov_narrow6_17_0_2_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 2 2 :=
  agree (xs:=[⟨45224,820,2275049,158641611570522102,7796⟩]) (by decide +kernel)
private theorem cov_narrow6_17_0_3_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 3 3 :=
  agree (xs:=[⟨45211,819,2275049,158670919178147054,8148⟩]) (by decide +kernel)
private theorem cov_narrow6_17_0_4_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 4 4 :=
  agree (xs:=[⟨45185,817,2275049,158682264341845286,8956⟩]) (by decide +kernel)
private theorem cov_narrow6_17_0_5_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 5 5 :=
  agree (xs:=[⟨45266,816,2275049,159542505394861841,9596⟩]) (by decide +kernel)
private theorem cov_narrow6_17_0_6_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2228207 2275050 6 6 :=
  agree (xs:=[⟨45108,802,2275049,159786626586758023,10881⟩]) (by decide +kernel)
private theorem cov_narrow6_17_1_0_0 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 2275050 3546309 0 6 :=
  agree (xs:=[⟨45013,788,2321433,160688638751003160,0⟩,⟨45759,795,2467960,166484331164264875,0⟩,⟨46064,769,2623533,172571359257947650,0⟩,⟨46784,769,2790296,179294048403289330,0⟩,⟨47332,756,2968131,186351646603040209,0⟩,⟨47743,735,3153760,193650662183224512,0⟩,⟨47787,695,3349002,201129456268969779,0⟩,⟨48557,695,3546308,209106123250162830,0⟩]) (by decide +kernel)
private theorem cov_narrow6_17_1_0_8 : Coverage 17 6 47005 21769 21769 21769 6 6 229914 584 99689318600722534337 3546309 4101913 0 6 :=
  agree (xs:=[⟨48594,658,3758085,217203853882079028,0⟩,⟨48891,636,3972663,225637273049340837,0⟩,⟨49353,636,4101912,230835958475253941,0⟩]) (by decide +kernel)
theorem plan_narrowFour17 : FlexiblePlanNarrowFour 17 6 := FlexibleNarrowFourCoverage.complete (.of_card card_narrow6_17 (((((((cov_narrow6_17_0_0_0.stack cov_narrow6_17_0_1_0).stack cov_narrow6_17_0_2_0).stack cov_narrow6_17_0_3_0).stack cov_narrow6_17_0_4_0).stack cov_narrow6_17_0_5_0).stack cov_narrow6_17_0_6_0).join (cov_narrow6_17_1_0_0.join cov_narrow6_17_1_0_8)))
end Aster71.Bevel
end

section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
namespace Aster71.Tests
open Layers Raw Census

def seventhGraphCap (b : ℕ) : ℕ :=
  if b=11 then 159000000000000000 else if b=12 then 181000000000000000 else
    if b=13 then 202000000000000000 else if b=14 then 223000000000000000 else 244000000000000000

theorem seventhGraphCap_valid {b : ℕ} (h₁ : 11≤b) (h₂ : b≤15) :
    565000000000000*firstCost (↑(b-1:ℕ)) 5 + discard b 7 ≤ (seventhGraphCap b:ℚ) := by
  have h : 565000000000000*180*(6*(b-1)*5^2)+fee b 7 b 7 ≤
      720*seventhGraphCap b+565000000000000*180*(3*5^3) := by interval_cases b <;> decide +kernel
  have hc := graph_cleared h
  push_cast at hc
  unfold firstCost
  norm_num at hc ⊢
  exact hc

theorem seventhGraphIncome {b : ℕ} (h₁ : 11≤b) (h₂ : b≤15)
    (hn : seventhGraphCap b ≤ income b 7) :
    565000000000000*firstCost (↑(b-1:ℕ)) 5 + discard b 7 ≤ (income b 7:ℚ) :=
  (seventhGraphCap_valid h₁ h₂).trans (by exact_mod_cast hn)

end Aster71.Tests
end
end

section
set_option autoImplicit false
set_option linter.all false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
noncomputable section

namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP E 2130706433] [Infinite E]
  {fam : Family} {y : K → Coord → E} {R H : Form k} {b n : ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

theorem PrimeCase.close_seventh_graph_budget (hh : PrimeCase fam y R H)
    (table : Concrete k fam y) (seed : Seed fam y R)
    (hi : Raw.index H = 7) (hb : H.totalDegree = b) (hl : 6≤b) (hu : b≤18)
    (hprice : 565000000000000*firstCost (↑(b-1:ℕ)) 5 + discard b 7 ≤ (n:ℚ))
    (hLarge : n < (hits fam y H).card)
    (ht : Clipped.endWeight (toE H) ≤ 1)
    (hd : pderiv 2 (pderiv 3 (toE H)) = 0) : False := by
  have hf := hh.full.graph_countC_five table (hh.toAtom.short seed)
    (show Raw.index H=5+2 from hi) (show b-1≤17 by omega)
    (by decide) (by decide) ht hd (by omega) (by omega : 5≤b-1)
    (show firstCost (↑(b-1:ℕ)) 5 ≤ firstCost (↑(b-1:ℕ)) 5 from le_rfl)
  rw [hi,hb] at hf
  apply hLarge.not_ge
  exact_mod_cast hf.trans hprice

end Aster71.Contact
end
end

noncomputable section
namespace Aster71.Swell.Affine
open Finset Banner
open scoped Classical
variable {a b c d e i l q u w x χ : ℕ} {xs : List Node}

structure CardWidthFlat (χ b u a w l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : ∀ q, 3≤q → q≤6 → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.increment a w b u q t*r t)≤c ∧
      ∀ t≤w,Mixed (lane χ) b u a w l e q t (r t)

theorem cardWidthFlat (hp : pageMix (lane χ) b u a w l e i x xs=true)
    (hb : b≤a) (hu : u≤w) (hU : 6≤u) (hn : u≠5) (hb₀ : 2≤b)
    (hc : ∀ q, 3≤q → q≤6 → plainCheck a w b u q i x c xs=true) :
    CardWidthFlat χ b u a w l e c := by
  obtain ⟨ha,hc'⟩ := page_basic hp
  refine ⟨ha,fun q hq hk => ⟨bdr u q i x xs,?_,?_⟩⟩
  · have he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b := by
      rcases (show q=3 ∨ q=4 ∨ q=5 ∨ q=6 by omega) with h|h|h|h
      · exact ⟨0,1,by omega⟩
      · exact ⟨2,0,by omega⟩
      · exact ⟨1,1,by omega⟩
      · exact ⟨0,2,by omega⟩
    have hh := plain_bound ha.large ha.residual hb hu (by omega) (by omega) he (hc q hq hk)
    rw [rowSeries_eq _ (by omega : 0<q) (Nat.zero_le _),←range_eq_Ico] at hh
    simpa only [count_eq ha.large ha.residual] using hh
  intro t ht
  simpa only [bdr,radius,if_neg hn,laneStride] using bdr_mix ha.positive (hk.trans hU) ht hc'

end Aster71.Swell.Affine
end

section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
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
variable {χ ξ : ℕ}
theorem interpolateFlatTilt (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
    (roof_start φ l a w) (roof_mono φ l a w)
    (fun _ => roof_finite) (fun t _ => hr t)
    (fun P hP => project_cap φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩



end Aster71.Bevel
end
end

namespace Aster71.Bevel
open Swell

def FlexibleFlatCoverage (b u χ i j g₀ g₁ : ℕ) :=
  ∀ h L g, h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    ∃ a w l d c, Affine.CardWidthFlat χ b u a w l d c ∧
      Tilt.FundsB b u a w w w u u l d c χ g L h

theorem FlexibleFlatCoverage.of_card {b u χ a w l d c i j g₀ g₁ : ℕ}
    (p : Affine.CardWidthFlat χ b u a w l d c)
    (h : Tilt.Coverage b u a w w w u u l d c χ i j g₀ g₁) :
    FlexibleFlatCoverage b u χ i j g₀ g₁ :=
  fun h₀ L g hh hd hi hj hg hk => ⟨a,w,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩

theorem FlexibleFlatCoverage.join {b u χ i j k g₀ g₁ : ℕ}
    (h₀ : FlexibleFlatCoverage b u χ i j g₀ g₁)
    (h₁ : FlexibleFlatCoverage b u χ j k g₀ g₁) : FlexibleFlatCoverage b u χ i k g₀ g₁ := by
  intro h L g hh hd hi hk hg ht
  by_cases hj : L<j
  · exact h₀ h L g hh hd hi hj hg ht
  exact h₁ h L g hh hd (by omega) hk hg ht

theorem FlexibleFlatCoverage.stack {b u χ i j g₀ g₁ g₂ : ℕ}
    (h₀ : FlexibleFlatCoverage b u χ i j g₀ g₁)
    (h₁ : FlexibleFlatCoverage b u χ i j (g₁+1) g₂) : FlexibleFlatCoverage b u χ i j g₀ g₂ := by
  intro h L g hh hd hi hj hg ht
  by_cases hk : g≤g₁
  · exact h₀ h L g hh hd hi hj hg hk
  exact h₁ h L g hh hd hi hj (by omega) ht

def FlexibleFlat (b u χ : ℕ) := FlexibleFlatCoverage b u χ (131071*b) ((b+u)*178344+1) 0 u

end Aster71.Bevel

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
theorem Trace.gapFlexibleFlat {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h1007 : D.natDegree ≤ 1007) (hq : Banner.width (toE H)≤6)
    (hi : Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.FlexibleFlat H.totalDegree (Raw.index H) χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := Nat.add_le_add_left h1007 131071
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le (by omega) τ.fits).le
  have ⟨hlo,hhi⟩ := slope_range H
  have hlow := altitude_degree d hh.prime.ne_zero
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) h1007 hlow
      ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hlow)
      (Nat.lt_succ_of_le hL) (Nat.zero_le _) (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  obtain ⟨r,hr,hs⟩ := p.supply _ (Plane.partial_width hh.full.derivative) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlatTilt hh.toAtom τ.positive (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve (Or.inr hi) hb hm hg hμ hS' (by omega)) hφ hF hr
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectBExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) (by omega) he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


theorem Trace.seventh14Flat (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H=7) (hb : H.totalDegree=14)
    (h1007 : D.natDegree≤1007) (hGate : floorCash 7≤cash 14 7)
    (pLinear : FlexiblePlanNarrowFour 14 7)
    (pFlat : FlexibleFlat 14 7 33) (pQ6 : FlexibleCrop 14 7 6 32)
    (p7 : Banner.width (toE H)=7 → Clipped.endWeight H=2 → False) : False := by
  have hU : Banner.width (toE H)≤7 := (Banner.width_bound _).trans (hh.full.index.le.trans hi.le)
  have hEnd : Clipped.endWeight H≤2 := by
    refine Finset.sup_le fun x hx => ?_
    have hw : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw [hi,Contact.ord_eq] at hw
    rw [Clipped.tag_eq]
    omega
  by_cases hW : Banner.width (toE H)=7
  · by_cases hTop : Clipped.endWeight H=2
    · exact p7 hW hTop
    have hLin : Clipped.endWeight (toE H)≤1 := by rw [Clipped.base_top]; omega
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inr hi) hLin (Plane.full_seven hW hLin) h1007
      (by rw [hi,hb]; exact pLinear)
  have hq : Banner.width (toE H)≤6 := by omega
  obtain ⟨χ,hχ,hInc,hg⟩ := τ.split_labels g hh (Or.inr hi)
  have hLabel : χ=32 ∨ χ=33 := by omega
  rcases hLabel with rfl|rfl
  · by_cases hTop : Clipped.endWeight H=2
    · have hEndEq : Clipped.endWeight (toE H)=2 := (Clipped.base_top H).trans hTop
      have hN : toE H≠0 := by
        intro h
        rw [h] at hEndEq
        simp [Clipped.endWeight,weightedTotalDegree] at hEndEq
      obtain ⟨x,hx,hMax⟩ := (toE H).support.exists_mem_eq_sup (support_nonempty.mpr hN)
        (Finsupp.weight Clipped.tag)
      change Clipped.endWeight (toE H)=Finsupp.weight Clipped.tag x at hMax
      rw [hEndEq,Clipped.tag_eq] at hMax
      have hx' : Banner.tail x≤Banner.width (toE H) := Finset.le_sup (f:=Finsupp.weight Banner.scale) hx
      rw [Banner.tail_eq] at hx'
      refine τ.gapFlexibleWidthCrop g hh (by omega) h1007 (by omega : Banner.width (toE H)=6) hTop
        (Or.inr hi) (by omega) (by omega) (by simpa only [hi,hb] using hGate) hχ hInc hg ?_
      rw [hi,hb]; exact pQ6
    have hLin : Clipped.endWeight (toE H)≤1 := by rw [Clipped.base_top]; omega
    by_cases hMix : pderiv 2 (pderiv 3 (toE H))=0
    · obtain ⟨table⟩ := g.table
      have hn : 250219999999999999 < (hits fam jets H).card := by
        simpa [Affine.lane,Affine.budget] using hInc
      have hFee := seventhGraphCap_valid (b:=14) (by decide) (by decide)
      exact hh.close_seventh_graph_budget table g.seed hi hb (by decide) (by decide)
        (hFee.trans (by norm_num [seventhGraphCap])) hn hLin hMix
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inr hi) hLin hMix h1007
        (by rw [hi,hb]; exact pLinear)
  · refine τ.gapFlexibleFlat g hh (by omega) h1007 hq hi (by omega)
      (by simpa only [hi,hb] using hGate) hχ hInc hg ?_
    rw [hi,hb]; exact pFlat

theorem Trace.seventhSmallFlat (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H=7) (hb : H.totalDegree=b) (hbl : 14≤b) (hbu : b≤15)
    (h1007 : D.natDegree≤1007) (hGate : floorCash 7≤cash b 7)
    (pLinear : FlexiblePlanNarrowFour b 7)
    (pFlat : FlexibleFlat b 7 33) (pQ6 : FlexibleCrop b 7 6 32)
    (p7 : Banner.width (toE H)=7 → Clipped.endWeight H=2 → False) : False := by
  have hU : Banner.width (toE H)≤7 := (Banner.width_bound _).trans (hh.full.index.le.trans hi.le)
  have hEnd : Clipped.endWeight H≤2 := by
    refine Finset.sup_le fun x hx => ?_
    have hw : Contact.ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw [hi,Contact.ord_eq] at hw
    rw [Clipped.tag_eq]
    omega
  by_cases hW : Banner.width (toE H)=7
  · by_cases hTop : Clipped.endWeight H=2
    · exact p7 hW hTop
    have hLin : Clipped.endWeight (toE H)≤1 := by rw [Clipped.base_top]; omega
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inr hi) hLin (Plane.full_seven hW hLin) h1007
      (by rw [hi,hb]; exact pLinear)
  have hq : Banner.width (toE H)≤6 := by omega
  obtain ⟨χ,hχ,hInc,hg⟩ := τ.split_labels g hh (Or.inr hi)
  have hLabel : χ=32 ∨ χ=33 := by omega
  rcases hLabel with rfl|rfl
  · by_cases hTop : Clipped.endWeight H=2
    · have hEndEq : Clipped.endWeight (toE H)=2 := (Clipped.base_top H).trans hTop
      have hN : toE H≠0 := by
        intro h
        rw [h] at hEndEq
        simp [Clipped.endWeight,weightedTotalDegree] at hEndEq
      obtain ⟨x,hx,hMax⟩ := (toE H).support.exists_mem_eq_sup (support_nonempty.mpr hN)
        (Finsupp.weight Clipped.tag)
      change Clipped.endWeight (toE H)=Finsupp.weight Clipped.tag x at hMax
      rw [hEndEq,Clipped.tag_eq] at hMax
      have hx' : Banner.tail x≤Banner.width (toE H) := Finset.le_sup (f:=Finsupp.weight Banner.scale) hx
      rw [Banner.tail_eq] at hx'
      refine τ.gapFlexibleWidthCrop g hh (by omega) h1007 (by omega : Banner.width (toE H)=6) hTop
        (Or.inr hi) (by omega) (by omega) (by simpa only [hi,hb] using hGate) hχ hInc hg ?_
      rw [hi,hb]; exact pQ6
    have hLin : Clipped.endWeight (toE H)≤1 := by rw [Clipped.base_top]; omega
    by_cases hMix : pderiv 2 (pderiv 3 (toE H))=0
    · obtain ⟨table⟩ := g.table
      have hn : 250219999999999999 < (hits fam jets H).card := by
        simpa [Affine.lane,Affine.budget] using hInc
      have hFee := seventhGraphCap_valid (b:=b) (by omega) hbu
      exact hh.close_seventh_graph_budget table g.seed hi hb (by omega) (by omega)
        (hFee.trans (by interval_cases b <;> norm_num [seventhGraphCap])) hn hLin hMix
    exact τ.haltFlexibleNarrowFour g hh (by omega) (Or.inr hi) hLin hMix h1007
        (by rw [hi,hb]; exact pLinear)
  · refine τ.gapFlexibleFlat g hh (by omega) h1007 hq hi (by omega)
      (by simpa only [hi,hb] using hGate) hχ hInc hg ?_
    rw [hi,hb]; exact pFlat

end Aster71.Swell
end
end

section
set_option autoImplicit false
namespace Aster71.Swell
open Bevel

def FlexiblePlanNarrow (b u : ℕ) := ∀ h L g,h≤1007 → (131071+h)*b≤L →
    L≤(b+u)*178344 → g≤u →
    ∃ a w l d c,Narrow b u a w l d c ∧
      FundsB b u a w w w u u l d c g L h

theorem flexible_of_planNarrow {b u : ℕ} (hp : PlanNarrow b u) : FlexiblePlanNarrow b u := by
  obtain ⟨a,w,l,d,c,p,hfund⟩ := hp
  intro h L g hh hd hL hg
  exact ⟨a,w,l,d,c,p,hfund h L g hh hd
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg⟩

def FlexibleNarrowCoverage (b u i j g₀ g₁ : ℕ) :=
    ∀ h L g,h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
      ∃ a w l d c,Narrow b u a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem FlexibleNarrowCoverage.of_card {b u a w l d c i j g₀ g₁ : ℕ}
    (p : Narrow b u a w l d c) (h : Bevel.Coverage b u a w w w u u l d c i j g₀ g₁) :
    FlexibleNarrowCoverage b u i j g₀ g₁ :=
  fun h₀ L g hh hd hi hj hg hk => ⟨a,w,l,d,c,p,h h₀ L g hh hd hi hj hg hk⟩

theorem FlexibleNarrowCoverage.join {b u i j k g₀ g₁ : ℕ}
    (h₀ : FlexibleNarrowCoverage b u i j g₀ g₁) (h₁ : FlexibleNarrowCoverage b u j k g₀ g₁) :
    FlexibleNarrowCoverage b u i k g₀ g₁ := by
  intro h L g hh hd hi hk hg ht
  by_cases hj : L<j
  · exact h₀ h L g hh hd hi hj hg ht
  exact h₁ h L g hh hd (by omega) hk hg ht

theorem FlexibleNarrowCoverage.stack {b u i j g₀ g₁ g₂ : ℕ}
    (h₀ : FlexibleNarrowCoverage b u i j g₀ g₁) (h₁ : FlexibleNarrowCoverage b u i j (g₁+1) g₂) :
    FlexibleNarrowCoverage b u i j g₀ g₂ := by
  intro h L g hh hd hi hj hg ht
  by_cases hk : g≤g₁
  · exact h₀ h L g hh hd hi hj hg hk
  exact h₁ h L g hh hd hi hj (by omega) ht

theorem FlexibleNarrowCoverage.complete {b u : ℕ}
    (p : FlexibleNarrowCoverage b u (131071*b) ((b+u)*178344+1) 0 u) :
    FlexiblePlanNarrow b u := by
  intro h L g hh hd hL hg
  exact p h L g hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg

end Aster71.Swell
end

section
set_option autoImplicit false
namespace Aster71.Swell
open Bevel

def FlexiblePlanB (b u : ℕ) := ∀ h L g,h≤1007 → (131071+h)*b≤L →
    L≤(b+u)*178344 → g≤u →
    ∃ a w l d c,Card b u a w l d c ∧
      FundsB b u a w w w u u l d c g L h

theorem flexible_of_planB {b u : ℕ} (hp : PlanB b u) : FlexiblePlanB b u := by
  obtain ⟨a,w,l,d,c,p,hfund⟩ := hp
  intro h L g hh hd hL hg
  exact ⟨a,w,l,d,c,p,hfund h L g hh hd
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg⟩

def FlexibleCoverage (b u i j g₀ g₁ : ℕ) :=
    ∀ h L g,h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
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
    (p : FlexibleCoverage b u (131071*b) ((b+u)*178344+1) 0 u) :
    FlexiblePlanB b u := by
  intro h L g hh hd hL hg
  exact p h L g hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hL) (Nat.zero_le g) hg

end Aster71.Swell
end

section
set_option linter.all false
set_option Elab.async false
section BevelHaltProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

theorem Trace.haltFlexibleB (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : FlexiblePlanB H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le (hd.trans (by decide)) τ.fits).le
  have ⟨hlo,hhi⟩ := slope_range H
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) τ.short
      (altitude_degree d hh.prime.ne_zero) hL (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh hu) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
end BevelHaltProof
end
