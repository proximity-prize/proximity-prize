-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky062
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasEdgeExclude71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem Survey.small_total (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hl : ∀ P ∈ I₀, Fast N C p P) : (∑ P ∈ I₀, area5 P 3) ≤ 42468807 :=
  (ss.fast_sum (n:=0) sd (by decide) hl (fun P hP => (hl P hP).advance_raw ss.weights)).trans (by
    norm_num [house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat])
theorem Fast.nograph (hf : Fast N C p P) (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hs : Nonconstant P 3) (hm : P ≤ stamp g w₀ z₀) : pEquation ∉ P := by
  intro he
  have h₀ : area5 P 3 ≤ 42468807 := by
    simpa using ss.small_total (I₀:={P}) sd (by simpa using hf)
  have h := graph_minimum (d:=2) hf.prime hf.dimP hs he hm
  have hh := (mul_le_mul_of_nonneg_left h Dual.B_pos.le).trans
    ((edge_t hf.dimP).trans h₀)
  norm_num [p7000,Dual.B] at hh
theorem Survey.surf_light_total (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hl : ∀ J ∈ I₀, Late N C J 2 middle) (hv : ∀ J ∈ I₀, TwoLight J) :
    (∑ J ∈ I₀, area5 J 2) ≤ 35000000 :=
  (ss.late_flat (d:=2) (b₁:=2) (M:=id) (U₀:=I₀) sd (by decide) (by decide)
    Function.injective_id.injOn hl (fun J hJ =>
      (hl J hJ).both ss.weights (by decide) (hv J hJ))).trans (by
        norm_num [width5,house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,
          lastAt,middle,start,Dual.val,Dual.unit,Certificate.rat])
theorem Late.nograph (hl : Late N C P 2 middle) (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hv : TwoLight P) (hs : Nonconstant P 3) (hm : P ≤ stamp g w₀ z₀) : pEquation ∉ P := by
  intro he
  have hl' : area5 P 2 ≤ 35000000 := by
    simpa using ss.surf_light_total (I₀:={P}) sd (by simpa using hl) (by simpa using hv)
  have h := graph_minimum (d:=1) hl.prime hl.dimP hs he hm
  have hh := (mul_le_mul_of_nonneg_left h Dual.B_pos.le).trans ((edge_t hl.dimP).trans hl')
  norm_num [p7000,Dual.B] at hh
theorem Survey.small_light (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hl : ∀ P ∈ I₀, Fast N C p P) (hv : ∀ P ∈ I₀, OneLight P) :
    (∑ P ∈ I₀, area5 P 3) ≤ 2595735 :=
  (ss.fast_sum (n:=1) sd (by decide) hl
    (fun P hP => (hl P hP).advance_one ss.weights (hv P hP))).trans (by
      norm_num [house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat])
end Iris71.Geo
end
end

/- AtlasSeedSingle71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem single_s (hz : On g w₀ J Γ) (hv : ¬ Nonconstant J 3) :
    (Γ.card:ℚ) ≤ 1 := by
  obtain ⟨c,hc⟩ := not_forall_not.mp hv
  have he (z : K) (hx : z ∈ Γ) : point g w₀ z 3 = c := by
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hz z hx _ hc
  suffices Γ.card ≤ 1 by exact_mod_cast this
  exact Finset.card_le_one.mpr fun x hx y hy =>
    seed_injective g w₀ ((he x hx).trans (he y hy).symm)
theorem single_t (hz : On g w₀ J Γ) (hv : ¬ Nonconstant J 4) :
    (Γ.card:ℚ) ≤ 1 := by
  let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
  obtain ⟨c,hc⟩ := not_forall_not.mp hv
  have he (z : K) (hx : z ∈ Γ) : point g w₀ z 3^p7000 = c := by
    rw [←(show point g w₀ z 4 = point g w₀ z 3^p7000 from seeds_eq g w₀ z)]
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hz z hx _ hc
  suffices Γ.card ≤ 1 by exact_mod_cast this
  exact Finset.card_le_one.mpr fun x hx y hy => seed_injective g w₀
    (frobenius_inj Ω p7000 ((he x hx).trans (he y hy).symm))
theorem seed_rise (hp : P.IsPrime) (hj : J.IsPrime) (hi : P ≤ J)
    (hd : seedIdeal P ≠ ⊥) (hf : pEquation ∉ P) (hg : pEquation ∈ J) :
    dim (seedIdeal J) = 0 := by
  let f : MvPolynomial (Fin 2) Ω := MvPolynomial.X 0^p7000 - MvPolynomial.X 1
  have he (D₀ : Ideal R) : f ∈ seedIdeal D₀ ↔ pEquation ∈ D₀ := by
    rw [seedIdeal,Ideal.mem_comap]
    unfold f
    rw [map_sub,map_pow,MvPolynomial.rename_X,MvPolynomial.rename_X]
    rfl
  have hs : seedIdeal P < seedIdeal J :=
    lt_of_le_not_ge (Ideal.comap_mono hi) fun h => hf ((he P).mp (h ((he J).mpr hg)))
  have ht : (seedIdeal P).IsPrime := hp.comap _
  have hu := dim_strict ht hs (show (seedIdeal J).IsPrime from hj.comap _).ne_top
  have hv := dim_strict (show (⊥ : Ideal (MvPolynomial (Fin 2) Ω)).IsPrime from inferInstance)
    (bot_lt_iff_ne_bot.mpr hd) ht.ne_top
  rw [dim_zero_ideal,Fintype.card_fin] at hv
  omega
theorem seed_constant (hj : J.IsPrime) (hd : dim (seedIdeal J) = 0)
    (hm : J ≤ stamp g w₀ z₀) : ¬ Nonconstant J 3 := by
  have ht : (seedIdeal J).IsPrime := hj.comap _
  have hs : (seedIdeal (stamp g w₀ z₀)).IsPrime := (stamp_prime ..).comap _
  have he := prime_eq_of_dim ht hs.ne_top (Ideal.comap_mono hm) (by rw [hd];exact Nat.zero_le _)
  let f : MvPolynomial (Fin 2) Ω := MvPolynomial.X 0 - MvPolynomial.C (point g w₀ z₀ 3)
  have hv (D₀ : Ideal R) : f ∈ seedIdeal D₀ ↔ shiftCoord 3 (point g w₀ z₀) ∈ D₀ := by
    rw [seedIdeal,Ideal.mem_comap]
    unfold f
    rw [map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
    rfl
  exact fun h => h _ ((hv J).mp (he.symm ▸ (hv _).mpr (shiftCoord_in _ _)))
end Iris71.Geo
end
end

/- AtlasSeedCount71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
theorem edge_charge (hp : P.IsPrime) (hd : dim P = d+1) (hi : seedIdeal P ≠ ⊥)
    (hf : pEquation ∉ P) (hz : On g w₀ P Γ) :
    (14448/88024:ℚ)^d * Γ.card ≤ p7000*edgeCost S P d + edgeCost T P d := by
  obtain ⟨D₀,hq⟩ := proper_cut hp hf hd
  have hh := div_sum hq hp hd hf hz (fun z _ => pEquation_zero g w₀ z)
    (show (0:ℚ) ≤ 14448^d by positivity) (price:=fun J => mixed J (List.replicate d wideBox))
    (by
      intro J hJ δ hδ hv
      obtain ⟨hj,hle,hf',hd'⟩ := hq.has J hJ
      have ho : (δ.card:ℚ) ≤ 1 := by
        rcases δ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
        · simp
        exact single_s hv (seed_constant hj (seed_rise hp hj hle hi hf hf')
          (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hv z hz' _ h))
      have he := area5_floor hj hd'
      rw [div_pow,area5,deg,hd'] at he
      exact (mul_le_of_le_one_right (by positivity) ho).trans
        ((div_le_div_iff_of_pos_right (by positivity)).mp he))
  have hl := ProperList.replicate (show Good wideBox from padded_good ..) d
  have hk (n : ℕ) {D : List (Ideal R)}
      (q : Divisor P (MvPolynomial.X 3 ^ n - MvPolynomial.X 4) d D) :
      (D.map (fun J => mixed J (List.replicate d wideBox))).sum ≤
      n*mixed P (S::List.replicate d wideBox) + mixed P (T::List.replicate d wideBox) := by
    have he := q.globals _ _ hl (by simp) ((S_good.pow n).mul T_good) (graph_member n)
    rw [mixed_mul hl (by simp [hd]) (S_good.pow n) T_good,mixed_pow hl (by simp [hd]) S_good] at he
    exact he
  rw [edgeCost,edgeCost,div_pow,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (hh.trans (hk p7000 hq)) (by positivity)
theorem surface_charge (hp : P.IsPrime) (hd : dim P = 2+1) (hi : seedIdeal P ≠ ⊥)
    (hf : pEquation ∉ P) (hz : On g w₀ P Γ) :
    ((28896*14448:ℚ)/88024^2) * Γ.card ≤ p7000*edgeCost S P 2 + edgeCost T P 2 := by
  obtain ⟨D₀,hq⟩ := proper_cut hp hf hd
  have hh := div_sum hq hp hd hf hz (fun z _ => pEquation_zero g w₀ z)
    (show (0:ℚ) ≤ 28896*14448 by positivity) (price:=fun J => mixed J (List.replicate 2 wideBox))
    (by
      intro J hJ δ hδ hv
      obtain ⟨hj,hle,hf',hd'⟩ := hq.has J hJ
      rcases δ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
      · have he := area5_floor hj hd'
        rw [div_pow,area5,deg,hd'] at he
        rw [Finset.card_empty,Nat.cast_zero,mul_zero]
        exact le_trans (by positivity) ((div_le_div_iff_of_pos_right (by positivity)).mp he)
      have ho := single_s hv (seed_constant hj (seed_rise hp hj hle hi hf hf')
          (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hv z hz' _ h))
      have he := marked_surface hj hd' (g:=g) (w₀:=w₀) (v:=z) (fun _ h => hv z hz' _ h)
      exact (mul_le_of_le_one_right (show (0:ℚ) ≤ 28896*14448 by positivity) ho).trans he)
  have hl := ProperList.replicate (show Good wideBox from padded_good ..) 2
  have hk (n : ℕ) {D : List (Ideal R)}
      (q : Divisor P (MvPolynomial.X 3 ^ n - MvPolynomial.X 4) 2 D) :
      (D.map (fun J => mixed J (List.replicate 2 wideBox))).sum ≤
      n*mixed P (S::List.replicate 2 wideBox) + mixed P (T::List.replicate 2 wideBox) := by
    have he := q.globals _ _ hl (by simp) ((S_good.pow n).mul T_good) (graph_member n)
    rw [mixed_mul hl (by simp [hd]) (S_good.pow n) T_good,mixed_pow hl (by simp [hd]) S_good] at he
    exact he
  rw [edgeCost,edgeCost,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (hh.trans (hk p7000 hq)) (by positivity)
theorem Fast.dependent_count (hf : Fast N C p P) (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hi : seedIdeal P ≠ ⊥) (hs : Nonconstant P 3) (hz : On g w₀ P Γ) :
    (Γ.card:ℚ) ≤ 371882391 * area5 P 3 := by
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · simpa using mul_nonneg (show (0:ℚ) ≤ 371882391 by norm_num)
      ((show (0:ℚ) ≤ (14448/88024)^3 by positivity).trans (area5_floor hf.prime hf.dimP))
  have he := hf.nograph ss sd hs (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hz z hz' _ h)
  have hh := surface_charge hf.prime hf.dimP hi he hz
  have hl := (edge_three hf.prime hf.dimP hs).1
  have ht := edge_t (d:=2) hf.dimP
  norm_num [p7000,Dual.A,Dual.B] at hh hl ht
  linarith only [hh,hl,ht,Nat.cast_nonneg (α:=ℚ) Γ.card]
theorem Late.dependent_count (hl : Late N C P 2 middle) (ss : Survey N G C E p tab)
    (sd : Schedule p c E) (hi : seedIdeal P ≠ ⊥) (h : TwoLight P) (hs : Nonconstant P 3)
    (hz : On g w₀ P Γ) :
    (Γ.card:ℚ) ≤ 13000000000 * edgeCost S P 1 + 3 * area5 P 2 := by
  have hu := edge_nn (d:=1) S_good hl.dimP
  have ht := edge_t (d:=1) hl.dimP
  have hw := edge_nn (d:=1) T_good hl.dimP
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · simpa using add_nonneg (mul_nonneg (show (0:ℚ) ≤ 13000000000 by norm_num) hu)
      (mul_nonneg (show (0:ℚ) ≤ 3 by norm_num) ((mul_nonneg Dual.B_pos.le hw).trans ht))
  have he := hl.nograph ss sd h hs (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hz z hz' _ h)
  have hh := edge_charge (d:=1) hl.prime hl.dimP hi he hz
  norm_num [p7000,Dual.B] at hh ht
  linarith only [hh,ht,hu,hw]
end Iris71.Geo
end
end

/- AtlasTrace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
def seedCap (a : ℕ) : Fin 2 → ℕ := ![a,0]
structure Trace (g : Decoders) (w₀ : K) (Γ : Finset K) (k d w a : ℕ) (q : ℚ) where
  e : (Fin 3 ⊕ Fin k) ≃ Fin (3+k)
  b : Fin k → ℕ
  pos : ∀ i, 0 < b i
  J : Ideal (MvPolynomial (Fin (3+k)) Ω)
  prime : J.IsPrime
  size : dim J = 1
  x : K → Fin (3+k) → Ω
  inj : Set.InjOn x ↑Γ
  on : ∀ z ∈ Γ, x z ∈ MvPolynomial.zeroLocus Ω J
  bound : mixed J [boxSpace e Ω d w b] ≤ q
  lift : ∀ {n F}, F ∈ tile slots d w (seedCap a) n →
    ∃ f, f ∈ tile e d w b n ∧ ∀ z, eval (x z) f = eval (point g w₀ z) F
namespace Trace
variable (tr : Trace g w₀ Γ k d w₁ a₁ q)
include tr
theorem proper (hs : Γ' ⊆ Γ) (hF : Bound Q₁ d w₁ (seedCap a₁))
    (hz : ∀ z ∈ Γ', eval (physicalPoint g w₀ z) Q₁ = 0)
    (hv : ∃ z ∈ Γ, eval (physicalPoint g w₀ z) Q₁ ≠ 0) : (Γ'.card:ℚ) ≤ q := by
  have h : includeRaw Q₁ ∈ tile slots d w₁ (seedCap a₁) 1 := by
    simpa [tile] using bound_raw.mp hF
  obtain ⟨f,hf,he⟩ := tr.lift h
  have he' (z : K) : aeval (tr.x z) f =
      algebraMap BaseField Ω (eval (physicalPoint g w₀ z) Q₁) := by
    rw [MvPolynomial.aeval_eq_eval,he,←MvPolynomial.aeval_eq_eval,raw_eval]
  have hn : f ∉ tr.J := by
    intro hh
    obtain ⟨z,hz',hv⟩ := hv
    have h₀ := tr.on z hz' f hh
    exact hv ((map_eq_zero_iff _ (algebraMap BaseField Ω).injective).mp ((he' z).symm.trans h₀))
  have hh := Height.point_cut (u:=Γ'.attach) (z:=fun z => tr.x z) tr.prime tr.size.le
    (box_good tr.e Ω d w₁ tr.b) hn (by simpa [tile] using hf)
    (fun i j h => Subtype.ext (tr.inj (hs i.property) (hs j.property) h))
    (fun z _ a ha => tr.on z (hs z.property) a ha)
    (fun z _ => by rw [he',hz _ z.property,map_zero])
  simpa using hh.trans tr.bound
end Trace
end Iris71.Geo
end
end

/- AtlasTracePrice71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
namespace Trace
variable (tr : Trace g w₀ Γ k d w₁ a₁ q)
include tr
theorem doubled {F : R} (hF : F ∈ tile slots (2*d) (2*w₁) (fun i => 2*seedCap a₁ i) n) :
    ∃ f, f ∈ tile tr.e (2*d) (2*w₁) (fun i => 2*tr.b i) n ∧
      ∀ z, eval (tr.x z) f = eval (point g w₀ z) F := by
  simp only [tile,←mul_assoc] at hF ⊢
  exact tr.lift (n:=n*2) hF
theorem regular (hw : 1 ≤ w₁) (hd : w₁ ≤ d) (hm : w₁ = 2*m)
    (hs : Γ' ⊆ Γ) (pk : Packet g w₀ Δ h) (hh : h ≤ 5433) (hΓ : Γ ⊆ Δ)
    (hF : Bound Q₁ d w₁ (seedCap a₁))
    (hz : ∀ z ∈ Γ', eval (physicalPoint g w₀ z) Q₁ = 0)
    (hv : ∀ z ∈ Γ', eval (physicalPoint g w₀ z) (pderiv 2 Q₁) ≠ 0) :
    (Γ'.card:ℚ) ≤ 262444*q := by
  have hx : ∀ z ∈ Γ', aeval (point g w₀ z) (includeRaw Q₁) = 0 :=
    fun z h => by rw [raw_eval,hz z h,map_zero]
  have hr : ∀ z ∈ Γ', eval (point g w₀ z) (includeRaw (implicitMotor Q₁).B) ≠ 0 := by
    intro z h
    apply (implicit_sep _).mpr
    rw [includeRaw,MvPolynomial.pderiv_map]
    change aeval (point g w₀ z) (includeRaw (pderiv 2 Q₁)) ≠ 0
    rw [raw_eval,ne_eq,map_eq_zero_iff _ (algebraMap BaseField Ω).injective]
    exact hv z h
  have hc := implicit_reads hx hr
  have hd' := implicit_speed hF hw hd
  obtain ⟨A₀,hA,he⟩ := tr.doubled hd'.tile_B
  choose G₀ hg he' using fun i => tr.doubled (hd'.tile_G i)
  have hu : Coverage tr.J tr.e (2*d) (2*w₁) (fun i => 2*tr.b i) :=
    Coverage.of_coordinates hd'.positive (hd'.positive.trans hd'.range)
      (fun i => .inl (Nat.mul_pos (by decide) (tr.pos i)))
  have h₁ : (Γ'.card:ℚ) ≤ 65611^1 * mixed tr.J (List.replicate 1
      (tile tr.e (2*d) (2*w₁) (fun i => 2*tr.b i) 2)) := by
    refine hu.price hd'.range hA (fun i _ => hg i) pk hh (hs.trans hΓ) ?_ ?_
      (tr.inj.mono (Finset.coe_subset.mpr hs)) tr.prime le_rfl tr.size
      (fun z h => tr.on z (hs h))
    · intro z h i hi
      rw [he,he']
      exact hc z h i hi
    intro z h
    rw [he];exact hr z h
  have h₂ : tile tr.e (2*d) (2*w₁) (fun i => 2*tr.b i) 2 =
      boxSpace tr.e Ω d w₁ tr.b ^ 4 := by
    subst w₁
    rw [tile,box_power_eq tr.e (by omega : 2*m ≤ d)]
    simp only [←mul_assoc]
    rfl
  rw [List.replicate_one,h₂,mixed_pow (l:=[]) (by simp [ProperList]) tr.size.le (box_good ..)] at h₁
  norm_num at h₁
  linarith only [tr.bound,h₁]
end Trace
end Iris71.Geo
end
end

/- AtlasTraceGrant71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
def grantSize (d m a : ℕ) := (m+1)^2*(d-m+1)*(a+1)
def Grant (g : Decoders) (w₀ : K) (Γ : Finset K) (d w a : ℕ) (H : Raw) : Prop :=
  H ≠ 0 ∧ Bound H d w (seedCap a) ∧ ∀ z ∈ Γ, eval (physicalPoint g w₀ z) H = 0
theorem obtain_grant (g : Decoders) (w₀ : K) (hd : 2*m ≤ d)
    (hc : Γ.card < grantSize d m a₁) :
    ∃ H : Raw, Grant g w₀ Γ d (2*m) a₁ H := by
  let D₀ := boxSpace slots BaseField d (2*m) (seedCap a₁)
  let T₀ : D₀ →ₗ[BaseField] (Γ → BaseField) := LinearMap.pi fun z =>
    (aeval (R:=BaseField) (physicalPoint g w₀ z)).toLinearMap.comp D₀.subtype
  have hm := boxSpace_rank slots BaseField hd (seedCap a₁) 1
  rw [pow_one] at hm
  have he : Module.finrank BaseField D₀ = grantSize d m a₁ := by
    simpa [seedCap,grantSize,Fin.prod_univ_two,D₀] using hm
  by_contra! hn
  have hi : Function.Injective T₀ := by
    apply (injective_iff_map_eq_zero T₀).mpr
    intro H hH
    apply Subtype.ext
    by_contra ht
    refine hn H ⟨ht,H.property,fun z hz => ?_⟩
    rw [←MvPolynomial.aeval_eq_eval]
    exact congrFun hH ⟨z,hz⟩
  have h₁ := LinearMap.finrank_le_finrank_of_injective hi
  rw [he] at h₁
  simp only [Module.finrank_pi,Fintype.card_coe] at h₁
  omega
theorem Trace.grant (tr : Trace g w₀ Γ k d w₁ a₁ q) (hd : 2*m ≤ d) (hw : 2*m ≤ w₁)
    (hq : 0 ≤ q) (hn : q+1 < grantSize d m a₁) (hc : q < Γ.card) :
    ∃ H : Raw, Grant g w₀ Γ d (2*m) a₁ H := by
  have h₀ : ⌊q⌋₊+1 ≤ Γ.card := Nat.succ_le_of_lt (Nat.floor_lt hq |>.mpr hc)
  have h₁ : ⌊q⌋₊+1 < grantSize d m a₁ := by
    exact_mod_cast (add_le_add_left (Nat.floor_le hq) (1:ℚ)).trans_lt hn
  obtain ⟨δ,hδ,hδ'⟩ := Finset.exists_subset_card_eq h₀
  obtain ⟨H,hH,hB,hz⟩ := obtain_grant g w₀ hd (Γ:=δ) (a₁:=a₁) (by omega)
  refine ⟨H,hH,hB,?_⟩
  by_contra! he
  have hk := tr.proper hδ (hB.mono_idx hw) hz he
  rw [hδ',Nat.cast_add,Nat.cast_one] at hk
  exact (Nat.lt_floor_add_one q).not_ge hk
theorem Grant.least (hG : ∃ H : Raw, Grant g w₀ Γ d w₁ a₁ H) :
    ∃ H : Raw, Grant g w₀ Γ d w₁ a₁ H ∧
      ∀ F : Raw, Grant g w₀ Γ d w₁ a₁ F → H.totalDegree ≤ F.totalDegree := by
  let Z₁ := fun n => ∃ H : Raw, Grant g w₀ Γ d w₁ a₁ H ∧ H.totalDegree = n
  have hex : ∃ n, Z₁ n := by obtain ⟨H,h⟩ := hG;exact ⟨_,H,h,rfl⟩
  obtain ⟨H,hH,hn⟩ := Nat.find_spec hex
  exact ⟨H,hH,fun F hF => hn.le.trans (Nat.find_min' hex ⟨F,hF,rfl⟩)⟩
end Iris71.Geo
end
end

/- AtlasTraceSeed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
theorem Grant.seed_only (hG : Grant g w₀ Γ d w₁ a₁ Q₁)
    (h₀ : degreeOf 0 Q₁ = 0) (h₁ : degreeOf 1 Q₁ = 0) (h₂ : degreeOf 2 Q₁ = 0) :
    Γ.card ≤ a₁ := by
  have hb : Bound Q₁ 0 0 (seedCap a₁) := by
    apply bound_iff.mpr
    intro e he
    have hx := degreeOf_le_iff.mp h₀.le _ he
    have hy := degreeOf_le_iff.mp h₁.le _ he
    have hz := degreeOf_le_iff.mp h₂.le _ he
    exact ⟨by omega,by omega,(bound_iff.mp hG.2.1 e he).2.2⟩
  have he : includeRaw Q₁ ∈ (varied Ω (MvPolynomial.X 3:R))^a₁ := by
    rw [←S_varied,S,seeds_pow]
    have hh : (fun i : Fin 2 => a₁*(![1,0] i)) = seedCap a₁ := by
      funext i;fin_cases i <;> simp [seedCap]
    rw [hh]
    exact bound_raw.mp hb
  let π := Polynomial.aeval (R:=Ω) (MvPolynomial.X 3:R)
  let W := (Polynomial.degreeLE Ω a₁).map π.toLinearMap
  have hh : (varied Ω (MvPolynomial.X 3:R))^a₁ ≤ W := by
    apply Height.varied_le
    intro i hi
    exact ⟨Polynomial.X^i,Polynomial.mem_degreeLE.mpr (by simpa using hi),Polynomial.aeval_X_pow _⟩
  obtain ⟨f,hf,hf'⟩ := hh he
  change Polynomial.aeval (MvPolynomial.X 3:R) f = includeRaw Q₁ at hf'
  have hn : f ≠ 0 := by
    intro h
    rw [h,map_zero] at hf'
    exact hG.1 (raw_injective (hf'.symm.trans (map_zero _).symm))
  have hc : Γ.image (fun z => point g w₀ z 3) ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot]
    have hv := congrArg (aeval (R:=Ω) (point g w₀ z)) hf'
    rw [←Polynomial.aeval_algHom_apply,MvPolynomial.aeval_X,raw_eval,hG.2.2 _ hz,map_zero] at hv
    simpa only [Polynomial.coe_aeval_eq_eval] using hv
  have hc' := Finset.card_le_card hc
  rw [Finset.card_image_of_injective _ (seed_injective g w₀)] at hc'
  exact hc'.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hf))))
end Iris71.Geo
end
end

/- AtlasTraceTurn71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
theorem raw_partial (h : Bound Q₁ d w₁ (seedCap a₁)) (j : Fin 5) :
    Bound (pderiv j Q₁) d w₁ (seedCap a₁) := by
  apply bound_iff.mpr
  intro e he
  obtain ⟨h₀,h₁,h₂,h₃⟩ := bound_iff.mp h _ (support_partial he)
  simp only [Finsupp.add_apply] at *
  exact ⟨by omega,by omega,by omega,by omega⟩
theorem Grant.usable (h : Grant g w₀ Γ d w₁ a₁ Q₁)
    (hm : ∀ F : Raw, Grant g w₀ Γ d w₁ a₁ F → Q₁.totalDegree ≤ F.totalDegree)
    (hd : d < p7000) (hj : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2) (hv : degreeOf i₀ Q₁ ≠ 0) :
    ∃ z ∈ Γ, eval (physicalPoint g w₀ z) (pderiv i₀ Q₁) ≠ 0 := by
  have hx : degreeOf i₀ Q₁ < p7000 := by
    apply lt_of_le_of_lt _ hd
    apply degreeOf_le_iff.mpr
    intro e he
    have ht := (bound_iff.mp h.2.1 _ he).1
    rcases hj with rfl | rfl | rfl <;> omega
  have hn : pderiv i₀ Q₁ ≠ 0 := by
    apply MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero
    rw [Ne,CharP.cast_eq_zero_iff BaseField p7000]
    exact fun hh => hx.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hh)
  by_contra! hh
  exact (partial_smaller hn).not_ge (hm _ ⟨hn,raw_partial h.2.1 _,hh⟩)
theorem drift_steps (hv : degreeOf 1 Q₁ = 0) (hw : degreeOf 2 Q₁ = 0) :
    degreeOf 2 (Flow.move Q₁) = 0 ∧ pderiv 1 (Flow.move Q₁) = pderiv 0 Q₁ := by
  have hd {F : Raw} (h : degreeOf 1 F = 0) : pderiv 1 F = 0 :=
    MvPolynomial.pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm h)
  have hx (j : Fin 5) : degreeOf j (pderivX Q₁) ≤ degreeOf j Q₁ :=
    degreeOf_le_iff.mpr fun _ h => degreeOf_le_iff.mp le_rfl _ (support_pderivX_subset Q₁ h)
  rw [Flow.move,Flow.slope,hd hv,mul_zero,mul_zero,add_zero,Flow.drift]
  constructor
  · apply Nat.eq_zero_of_le_zero
    apply (MvPolynomial.degreeOf_add_le _ _ _).trans
    apply max_le ((hx _).trans hw.le)
    apply (MvPolynomial.degreeOf_mul_le _ _ _).trans
    have hh := (deriv_degree 2 0 Q₁).trans hw.le
    simpa [MvPolynomial.degreeOf_X] using hh
  rw [map_add,hd (Nat.eq_zero_of_le_zero ((hx _).trans hv.le)),MvPolynomial.pderiv_mul,
    hd (Nat.eq_zero_of_le_zero ((deriv_degree 1 0 Q₁).trans hv.le)),pderiv_X_self]
  simp
theorem doubled_nonzero {z : K} (h : eval (physicalPoint g w₀ z) Q₁ ≠ 0) :
    eval (physicalPoint g w₀ z) (2*Q₁) ≠ 0 := by
  have hn : ((2:ℕ):BaseField) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff BaseField p7000]
    decide
  rw [map_mul,map_ofNat]
  exact mul_ne_zero (by simpa using hn) h
end Iris71.Geo
end
end

/- AtlasTraceMotion71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
theorem Grant.use_move (hG : Grant g w₀ Γ d w₁ a₁ Q₁) (hv : degreeOf 2 Q₁ = 0)
    (z : K) (hz : z ∈ Γ) : eval (physicalPoint g w₀ z) (Flow.move Q₁) = 0 := by
  rw [move_eval _ _ _ _ hv,hG.2.2 _ hz,dX_zero]
theorem grant_motion (hg : ∃ Q : Raw, Grant g w₀ Γ d w₁ a₁ Q)
    (hc : a₁ < Γ.card) (hd : d < p7000) :
    ∃ F : Raw, Bound F d (w₁+2) (seedCap a₁) ∧
      (∀ z ∈ Γ, eval (physicalPoint g w₀ z) F = 0) ∧
      ∃ z ∈ Γ, eval (physicalPoint g w₀ z) (pderiv 2 F) ≠ 0 := by
  obtain ⟨H,hH,hm⟩ := Grant.least hg
  by_cases hw : degreeOf 2 H = 0
  · by_cases hv : degreeOf 1 H = 0
    · have h₀ : degreeOf 0 H ≠ 0 := fun e => hc.not_ge (hH.seed_only e hv hw)
      obtain ⟨z,hz,hz'⟩ := hH.usable hm hd (.inl rfl) h₀
      obtain ⟨hu,hv'⟩ := drift_steps hv hw
      refine ⟨Flow.move (Flow.move H),hH.2.1.move.move,fun i hi => ?_,z,hz,?_⟩
      · rw [move_eval _ _ _ _ hu,hH.use_move hw _ hi,dX_zero]
      rw [active_slope hu,Flow.slope,hv']
      exact doubled_nonzero hz'
    obtain ⟨z,hz,hz'⟩ := hH.usable hm hd (.inr (.inl rfl)) hv
    refine ⟨Flow.move H,hH.2.1.move.mono_idx (by omega),hH.use_move hw,z,hz,?_⟩
    rw [active_slope hw,Flow.slope]
    exact doubled_nonzero hz'
  exact ⟨H,hH.2.1.mono_idx (by omega),hH.2.2,hH.usable hm hd (.inr (.inr rfl)) hw⟩
theorem Trace.payment (tr : Trace g w₀ Γ k d (2*m+2) a₁ q)
    (pk : Packet g w₀ Δ h) (hh : h ≤ 5433) (hΓ : Γ ⊆ Δ)
    (hd : 2*m+2 ≤ d) (hl : d < p7000) (hq : 0 ≤ q)
    (hn : q+1 < grantSize d m a₁) (hc : a₁ < Γ.card) :
    (Γ.card:ℚ) ≤ 262445*q := by
  by_cases ht : (Γ.card:ℚ) ≤ q
  · linarith
  obtain ⟨H,hH,hz,hv⟩ := grant_motion (tr.grant (m:=m) (by omega) (by omega) hq hn (lt_of_not_ge ht)) hc hl
  let δ := Γ.filter (fun z => eval (physicalPoint g w₀ z) (pderiv 2 H) = 0)
  have hs : δ ⊆ Γ := Finset.filter_subset ..
  have h₁ := tr.proper hs (raw_partial hH 2) (fun z h => (mem_filter.mp h).2) hv
  have h₂ := tr.regular (by omega) hd (by omega : 2*m+2=2*(m+1))
    (Finset.sdiff_subset (s:=Γ) (t:=δ)) pk hh hΓ hH
    (fun i hi => hz i (mem_sdiff.mp hi).1)
    (fun i hi he => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,he⟩))
  have he : ((Γ \ δ).card:ℚ) + δ.card = Γ.card := by exact_mod_cast card_sdiff_add_card_eq_card hs
  linarith only [h₁,h₂,he]
end Iris71.Geo
end
end

/- AtlasTraceJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
theorem jet_trace (pk : Packet g w₀ Δ h) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim (jetIdeal P) = 1) (hz : On g w₀ P Γ) :
    Nonempty (Trace g w₀ Γ 0 11003 3612 0 (11003*jetMass P)) := by
  refine ⟨threeSlots,(fun _ => 0),fun i => Fin.elim0 i,jetIdeal P,hp.comap _,hd,
    jets g w₀,jets_inj pk hs,?_,?_,?_⟩
  · intro z h' f hf
    rw [MvPolynomial.aeval_eq_eval,jets_eval,← MvPolynomial.aeval_eq_eval]
    exact hz z h' (fromJet f) hf
  · let D := boxSpace threeSlots Ω 11003 3612 (fun _ => 0)
    have hd' : Good D := box_good ..
    have he : D^8 = jetBox := by
      unfold D jetBox paddedBox
      rw [show 3612=2*1806 from rfl,box_power_eq threeSlots (by decide : 2*1806 ≤ 11003)]
      congr 1
      funext i
      exact Fin.elim0 i
    rw [jetMass,←he,deg_pow hd',hd,deg,hd,List.replicate_one]
    exact le_of_eq (by simp only [D]; norm_num; ring)
  intro n F hF
  obtain ⟨f,hf,rfl⟩ := pull_jet (d:=11003) (w:=3612) (n:=n) hF
  exact ⟨f,hf,fun z => jets_eval ..⟩
theorem jet_count (pk : Packet g w₀ Δ h) (hh : h ≤ 5433) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim (jetIdeal P) = 1) (hz : On g w₀ P Γ) (hc : jetMass P ≤ 2600000) :
    (Γ.card:ℚ) ≤ 2887682335 * jetMass P := by
  have hx := jetMass_nn P
  rcases Γ.eq_empty_or_nonempty with rfl | h₀
  · simp only [card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) hx
  obtain ⟨tr⟩ := jet_trace pk hs hp hd hz
  have hm : 11003*jetMass P+1 < grantSize 11003 1805 0 := by
    norm_num [grantSize];linarith only [hc]
  have hu := Trace.payment (m:=1805) tr pk hh hs (by decide) (by decide)
    (mul_nonneg (by norm_num) hx) hm (card_pos.mpr h₀)
  linarith only [hu,hx]

/-- On the forward side the larger edge bound requires more interpolation slots.
Here the fourth power of the test box is the full jet box. -/
theorem jet_trace_four (pk : Packet g w₀ Δ h) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim (jetIdeal P) = 1) (hz : On g w₀ P Γ) :
    Nonempty (Trace g w₀ Γ 0 22006 7224 0 (22006*jetMass P)) := by
  refine ⟨threeSlots,(fun _ => 0),fun i => Fin.elim0 i,jetIdeal P,hp.comap _,hd,
    jets g w₀,jets_inj pk hs,?_,?_,?_⟩
  · intro z h' f hf
    rw [MvPolynomial.aeval_eq_eval,jets_eval,← MvPolynomial.aeval_eq_eval]
    exact hz z h' (fromJet f) hf
  · let D := boxSpace threeSlots Ω 22006 7224 (fun _ => 0)
    have hd' : Good D := box_good ..
    have he : D^4 = jetBox := by
      unfold D jetBox paddedBox
      rw [show 7224=2*3612 from rfl,box_power_eq threeSlots (by decide : 2*3612 ≤ 22006)]
      congr 1
      funext i
      exact Fin.elim0 i
    rw [jetMass,←he,deg_pow hd',hd,deg,hd,List.replicate_one]
    exact le_of_eq (by simp only [D]; norm_num; ring)
  intro n F hF
  obtain ⟨f,hf,rfl⟩ := pull_jet (d:=22006) (w:=7224) (n:=n) hF
  exact ⟨f,hf,fun z => jets_eval ..⟩
theorem jet_count_four (pk : Packet g w₀ Δ h) (hh : h ≤ 5433) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim (jetIdeal P) = 1) (hz : On g w₀ P Γ) (hc : jetMass P ≤ 2934559) :
    (Γ.card:ℚ) ≤ 5775364670 * jetMass P := by
  have hx := jetMass_nn P
  rcases Γ.eq_empty_or_nonempty with rfl | h₀
  · simp only [card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) hx
  obtain ⟨tr⟩ := jet_trace_four pk hs hp hd hz
  have hm : 22006*jetMass P+1 < grantSize 22006 3611 0 := by
    norm_num [grantSize];linarith only [hc]
  have hu := Trace.payment (m:=3611) tr pk hh hs (by decide) (by decide)
    (mul_nonneg (by norm_num) hx) hm (card_pos.mpr h₀)
  linarith only [hu,hx]
end Iris71.Geo
end
end

/- AtlasTraceFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
open Atlas71.Last
variable {m₀ : Fin 4 →₀ ℕ}
theorem cast_mem (f : Ring4) (d w a : ℕ) :
    incl Ω 4 f ∈ boxSpace slots Ω d w (seedCap a) ↔
    f ∈ boxSpace fourSlots Ω d w (fun _ => a) := by
  rw [incl,boxSpace,boxSpace,MvPolynomial.mem_restrictSupport_iff,MvPolynomial.mem_restrictSupport_iff,
    MvPolynomial.support_rename_of_injective (Fin.castSucc_injective _)]
  have hh (m : Fin 4 →₀ ℕ) : Finsupp.mapDomain Fin.castSucc m ∈ box slots d w (seedCap a) ↔
      m ∈ box fourSlots d w (fun _ => a) := by
    let r := Finsupp.mapDomain Fin.castSucc m
    have h₀ : r 0 = m 0 := Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 0
    have h₁ : r 1 = m 1 := Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 1
    have h₂ : r 2 = m 2 := Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 2
    have h₃ : r 3 = m 3 := Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 3
    have h₄ : r 4 = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨i,h⟩;fin_cases i <;> contradiction)
    change (r 0+r 1+r 2 ≤ d ∧ r 1+2*r 2 ≤ w ∧ _) ↔
      (m 0+m 1+m 2 ≤ d ∧ m 1+2*m 2 ≤ w ∧ _)
    rw [h₀,h₁,h₂]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    constructor
    · intro hs i
      fin_cases i
      exact h₃.ge.trans (hs 0)
    intro hs i
    fin_cases i
    · exact h₃.le.trans (hs 0)
    exact h₄.le
  constructor
  · exact fun h m hm => (hh m).mp (h (mem_image.mpr ⟨m,hm,rfl⟩))
  intro h m hm
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
  exact (hh t).mpr (h ht)
theorem lift_cast (hf : F ∈ tile slots d w₁ (seedCap a₁) n) :
    ∃ f, f ∈ tile fourSlots d w₁ (fun _ => a₁) n ∧ incl Ω 4 f = F := by
  have he : (fun i => n * seedCap a₁ i) = seedCap (n*a₁) := by
    funext i;fin_cases i <;> simp [seedCap]
  rw [tile,he] at hf
  have hx := ((box_mem slots).mp hf).2.2 1
  rw [seed_wt] at hx
  have h₀ : degreeOf 4 F = 0 := Nat.eq_zero_of_le_zero hx
  have hh : ∃ f : Ring4, incl Ω 4 f = F := by
    apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 4)
    intro i hi
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    exact (mem_vars_iff_degreeOf_ne_zero.mp hi h₀).elim
  obtain ⟨f,rfl⟩ := hh
  exact ⟨f,(cast_mem f _ _ _).mp hf,rfl⟩
end Iris71.Geo
end
end

/- AtlasTraceReverse71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
open Atlas71.Last
abbrev reverseBox := boxSpace fourSlots Ω 347 114 (fun _ => 12332)
theorem reverse_good : Good reverseBox := box_good ..
theorem carry_room (n : ℕ) (hn : n ≤ 253) : carry (incl Ω 4) (reverseBox^n) ≤ wideBox := by
  rw [reverseBox,show 114=2*57 from rfl,box_power_eq fourSlots (by decide : 2*57 ≤ 347)]
  rintro _ ⟨f,hf,rfl⟩
  have hh := (cast_mem f _ _ _).mpr (show f ∈ boxSpace fourSlots Ω (n*347) (n*(2*57))
    (fun _ => n*12332) from hf)
  apply box_incl slots _ _ _ hh
  · change n*347 ≤ 88024;omega
  · change n*(2*57) ≤ 28896;omega
  intro i
  fin_cases i
  · change n*12332 ≤ 3612000;omega
  exact Nat.zero_le _
theorem reverse_bound (hp : P.IsPrime) (hd : dim P = 2) (hb : dim (base (n:=4) P) = 1) :
    mixed (base P) [reverseBox] ≤ 88024/253 * edgeCost T P 1 := by
  have hl : ProperList [reverseBox^253] := by
    simpa [ProperList] using reverse_good.pow 253
  have hh := cylinder_bound (n:=4) hp (by rw [hb,hd]) hl (by simp [hb])
  rw [List.map_cons,List.map_nil,mixed_pow (l:=[]) (by simp [ProperList]) hb.le reverse_good,
    show ray Ω 4 = T from T_varied.symm] at hh
  have hv := carry_good (incl Ω 4) (reverse_good.pow 253)
  have hu : Good wideBox := padded_good ..
  have h₁ := mixed_mono (I:=P) (l:=[T]) (by simpa [ProperList] using T_good)
    hd.le hv hu (carry_room 253 le_rfl)
  rw [mixed_perm (repeat_pair hv T_good) hd.le (List.Perm.swap ..),
      mixed_perm (repeat_pair hu T_good) hd.le (List.Perm.swap ..)] at h₁
  rw [edgeCost,List.replicate_one]
  push_cast at hh
  linarith only [hh,h₁]
theorem reverse_trace (hp : P.IsPrime) (hd : dim P = 2) (hb : dim (base (n:=4) P) = 1)
    (hz : On g w₀ P Γ) :
    Nonempty (Trace g w₀ Γ 1 347 114 12332 (88024/253 * edgeCost T P 1)) := by
  refine ⟨fourSlots,(fun _ => 12332),fun i => by decide,base (n:=4) P,hp.comap _,hb,
    fun z => point g w₀ z ∘ Fin.castSucc,?_,?_,reverse_bound hp hd hb,?_⟩
  · intro z _ y _ he
    exact seed_injective g w₀ (congrFun he 3)
  · intro z h f hf
    rw [MvPolynomial.aeval_eq_eval,←MvPolynomial.eval_rename,←MvPolynomial.aeval_eq_eval]
    exact hz z h _ hf
  intro n F hF
  obtain ⟨f,hf,rfl⟩ := lift_cast hF
  exact ⟨f,hf,fun z => (MvPolynomial.eval_rename ..).symm⟩
end Iris71.Geo
end
end

/- AtlasTraceCounts71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
open Atlas71.Last
theorem trace_area (hp : P.IsPrime) (hd : dim P = 2) (ht : dim (jetIdeal P) = 1)
    (hi : dim (removeOne i₀ P) = 2) (hs : i₀ = 3 ∨ i₀ = 4) :
    jetMass P ≤ edgeCost (segment i₀) P 1 := by
  have hu : Good (segment i₀) := varied_good _
  have hh := seed_deg hp (by rw [hd,ht]) (hd.trans hi.symm) hs (n:=1) (.inl rfl)
  rw [ht,List.replicate_one,Nat.cast_one,one_mul] at hh
  have hv : Good wideBox := padded_good ..
  have hx := mixed_mono (I:=P) (l:=[segment i₀]) (by simpa [ProperList] using hu)
    hd.le jet_good hv jet_wide
  rw [mixed_perm (repeat_pair jet_good hu) hd.le (List.Perm.swap ..),
      mixed_perm (repeat_pair hv hu) hd.le (List.Perm.swap ..)] at hx
  rw [jetMass,ht,edgeCost,List.replicate_one]
  exact div_le_div_of_nonneg_right (hh.trans hx) (by positivity)
theorem trace_reverse (hp : P.IsPrime) (hd : dim P = 2) (ht : dim (jetIdeal P) = 1)
    (hi : dim (removeOne 3 P) ≠ 2) :
    dim (base (n:=4) P) = 1 ∧ 14448/88024 ≤ edgeCost T P 1 := by
  have hm := jet_steps hp 3
  obtain h|h := select_seed hp (by omega)
  · omega
  have he := trace_area hp hd ht (i₀:=4) (by omega) (.inr rfl)
  rw [segment,←T_varied] at he
  have hx := jetMass_floor hp
  rw [ht,pow_one] at hx
  rw [←first_base]
  exact ⟨by omega,hx.trans he⟩
theorem reverse_fee (pk : Packet g w₀ Δ h) (hh : h ≤ 5433) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim P = 2) (ht : dim (jetIdeal P) = 1) (hi : dim (removeOne 3 P) ≠ 2)
    (hz : On g w₀ P Γ) (hc : edgeCost T P 1 ≤ 32875000) :
    (Γ.card:ℚ) ≤ 91310114 * edgeCost T P 1 := by
  obtain ⟨hb,h₀⟩ := trace_reverse hp hd ht hi
  by_cases hΓ : 12332 < Γ.card
  · obtain ⟨tr⟩ := reverse_trace hp hd hb hz
    have hm : 88024/253 * edgeCost T P 1+1 < grantSize 347 56 12332 := by
      norm_num [grantSize];linarith only [hc]
    have hu := Trace.payment (m:=56) tr pk hh hs (by decide) (by decide)
      (by linarith only [h₀]) hm hΓ
    linarith only [hu,h₀]
  have h₁ : (Γ.card:ℚ) ≤ 12332 := by exact_mod_cast (not_lt.mp hΓ)
  linarith only [h₁,h₀]
theorem larger_room {d m a₁ n r : ℕ} (hd : 2*m+2 ≤ d)
    (h₀ : n*d ≤ 88024) (h₁ : n*(2*m+2) ≤ 28896) (h₂ : n*a₁ ≤ 3612000+r) :
    carry (incl Ω 4) ((boxSpace fourSlots Ω d (2*m+2) (fun _ => a₁))^n) ≤ wideBox * S^r := by
  rw [full_face,mul_right_comm _ (T^277200),mul_assoc «Y»,←pow_add,←seedBox]
  rw [show 2*m+2 = 2*(m+1) by omega,box_power_eq fourSlots (by omega : 2*(m+1) ≤ d)]
  rintro _ ⟨f,hf,rfl⟩
  have hh := (cast_mem f _ _ _).mpr (show f ∈ boxSpace fourSlots Ω (n*d) (n*(2*(m+1)))
    (fun _ => n*a₁) from hf)
  apply box_incl slots _ _ _ hh
  · exact h₀
  · rw [show 2*(m+1) = 2*m+2 by omega];exact h₁
  intro i
  fin_cases i
  · exact h₂
  exact Nat.zero_le _

theorem broad_bound (hp : P.IsPrime) (hd : dim P = 2) (hb : dim (base (n:=4) P) = 1)
    {U : Submodule Ω Ring4} (hu' : Good U) {u r : ℕ} (hr : carry (incl Ω 4) (U^u) ≤ wideBox * S^r)
    (hn : 0 < u) {q : ℚ} (hy : 88024 * edgeCost T P 1 +
      (r:ℚ) * (88024/277200) * edgeCost S P 1 ≤ (u:ℚ) * q) :
    mixed (base P) [U] ≤ q := by
  have hl : ProperList [U^u] := by
    simpa [ProperList] using hu'.pow u
  have hh := cylinder_bound (n:=4) hp (by rw [hb,hd]) hl (by simp [hb])
  rw [List.map_cons,List.map_nil,mixed_pow (l:=[]) (by simp [ProperList]) hb.le hu',
    show ray Ω 4 = T from T_varied.symm] at hh
  have hv := carry_good (incl Ω 4) (hu'.pow u)
  have hu : Good wideBox := padded_good ..
  have step (r : ℕ) (h : carry (incl Ω 4) (U^u) ≤ wideBox*S^r) :
      mixed P [T,carry (incl Ω 4) (U^u)] ≤ mixed P [T,wideBox] + r * mixed P [S,T] := by
    have h₁ := mixed_mono (I:=P) (l:=[T]) (by simpa [ProperList] using T_good)
      hd.le hv (hu.mul (S_good.pow r)) h
    rw [mixed_perm (repeat_pair hv T_good) hd.le (List.Perm.swap ..),
        mixed_plus (J:=P) (L:=[T]) (by simpa [ProperList] using T_good) hd.le hu S_good r,
        mixed_perm (repeat_pair hu T_good) hd.le (List.Perm.swap ..)] at h₁
    exact h₁
  have h₁ := step r hr
  have h₂ := mixed_nonneg (I:=P) (repeat_pair (jet_good.mul (S_good.pow 3612000)) S_good) hd.le
  have h₃ : 277200 * mixed P [S,T] ≤ mixed P [S,wideBox] := by
    rw [mixed_perm (repeat_pair S_good T_good) hd.le (List.Perm.swap ..),
      mixed_perm (repeat_pair S_good hu) hd.le (List.Perm.swap ..),full_face,
      mixed_plus (J:=P) (L:=[S]) (by simpa [ProperList] using S_good) hd.le
        (jet_good.mul (S_good.pow 3612000)) T_good 277200]
    push_cast
    linarith only [h₂]
  simp only [edgeCost,List.replicate_one] at hy
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < u by exact_mod_cast hn)
  linarith only [hh,h₁,hy,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) r)]

theorem broad_local (pk : Packet g w₀ Δ h) (hh : h ≤ 5433) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim P = 2) (hb : dim (base (n:=4) P) = 1) (hz : On g w₀ P Γ)
    (u m d a₁ r : ℕ) (q : ℚ) (hd' : 2*m+2 ≤ d) (hc : d < p7000)
    (h₀ : u*d ≤ 88024) (h₁ : u*(2*m+2) ≤ 28896) (h₂ : u*a₁ ≤ 3612000+r)
    (ha : 0 < a₁) (hn : 0 < u) (hi : a₁ < Γ.card)
    (hy : 88024 * edgeCost T P 1 + (r:ℚ)*(88024/277200)*edgeCost S P 1 ≤ (u:ℚ)*q)
    (hx : 0 ≤ q) (hm : q+1 < grantSize d m a₁) :
    (Γ.card:ℚ) ≤ 262445*q := by
  have bound := broad_bound hp hd hb (box_good ..) (larger_room hd' h₀ h₁ h₂) hn hy
  suffices Nonempty (Trace g w₀ Γ 1 d (2*m+2) a₁ q) by
    exact Trace.payment this.some pk hh hs hd' hc hx hm hi
  refine ⟨fourSlots,(fun _ => a₁),fun i => ha,base (n:=4) P,hp.comap _,hb,
    fun z => point g w₀ z ∘ Fin.castSucc,?_,?_,bound,?_⟩
  · intro z _ y _ he
    exact seed_injective g w₀ (congrFun he 3)
  · intro z h f hf
    rw [MvPolynomial.aeval_eq_eval,←MvPolynomial.eval_rename,←MvPolynomial.aeval_eq_eval]
    exact hz z h _ hf
  intro n F hF
  obtain ⟨f,hf,rfl⟩ := lift_cast hF
  exact ⟨f,hf,fun z => (MvPolynomial.eval_rename ..).symm⟩
set_option maxHeartbeats 4500000 in
theorem broad_fee (pk : Packet g w₀ Δ h) (hh : h ≤ 5433) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim P = 2) (ht : dim (jetIdeal P) = 1) (hi : dim (removeOne 3 P) ≠ 2)
    (hz : On g w₀ P Γ) (hc : edgeCost T P 1 ≤ 38238190) :
    (Γ.card:ℚ) ≤ 13620446529 * edgeCost S P 1 + 31000000 * edgeCost T P 1 := by
  have h₂ := edge_nn (d:=1) S_good hd
  obtain ⟨hb,h₀⟩ := trace_reverse hp hd ht hi
  by_cases hΓ : 200000 < Γ.card
  case neg =>
    have h₃ : (Γ.card:ℚ) ≤ 200000 := by exact_mod_cast (not_lt.mp hΓ)
    linarith only [h₃,h₀,h₂]
  have step (u m d a₁ r : ℕ) (q : ℚ) := broad_local pk hh hs hp hd hb hz u m d a₁ r q
  by_cases hR : 4429*edgeCost T P 1 ≤ 1000000*edgeCost S P 1
  · have hv := step 253 56 347 14276 0 (34793/100*edgeCost T P 1+0*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000*edgeCost S P 1 ≤ 4429*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 2174*edgeCost T P 1 ≤ 1000000*edgeCost S P 1
  · have hv := step 481 29 183 76925 33388925 (18301/100*edgeCost T P 1+22043*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hL,hR]
  have hL : 1000000*edgeCost S P 1 ≤ 2174*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1632*edgeCost T P 1 ≤ 1000000*edgeCost S P 1
  · have hv := step 555 25 158 91812 47343660 (15861/100*edgeCost T P 1+27088*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hL,hR]
  have hL : 1000000*edgeCost S P 1 ≤ 1632*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1396*edgeCost T P 1 ≤ 1000000*edgeCost S P 1
  · have hv := step 602 23 146 106037 60222274 (14622/100*edgeCost T P 1+31767*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hL,hR]
  have hL : 1000000*edgeCost S P 1 ≤ 1396*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1268*edgeCost T P 1 ≤ 1000000*edgeCost S P 1
  · have hv := step 628 22 140 114398 68229944 (14017/100*edgeCost T P 1+34501*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hL,hR]
  have hL : 1000000*edgeCost S P 1 ≤ 1268*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1191*edgeCost T P 1 ≤ 1000000*edgeCost S P 1
  · have hv := step 628 22 140 110847 65999916 (14017/100*edgeCost T P 1+33373*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hL,hR]
  have hL : 1000000*edgeCost S P 1 ≤ 1191*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1128*edgeCost T P 1 ≤ 1000000*edgeCost S P 1
  · have hv := step 656 21 134 124073 77779888 (13419/100*edgeCost T P 1+37651*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hL,hR]
  have hL : 1000000*edgeCost S P 1 ≤ 1128*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1076*edgeCost T P 1 ≤ 1000000*edgeCost S P 1
  · have hv := step 656 21 134 121886 76345216 (13419/100*edgeCost T P 1+36957*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hL,hR]
  have hL : 1000000*edgeCost S P 1 ≤ 1076*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1028*edgeCost T P 1 ≤ 1000000*edgeCost S P 1
  · have hv := step 687 20 128 138006 91198122 (12813/100*edgeCost T P 1+42154*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hL,hR]
  have hL : 1000000*edgeCost S P 1 ≤ 1028*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 960*edgeCost T P 1 ≤ 1000000*edgeCost S P 1
  · have hv := step 687 20 128 135833 89705271 (12813/100*edgeCost T P 1+41464*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hL,hR]
  have hL : 1000000*edgeCost S P 1 ≤ 960*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 864*edgeCost T P 1 ≤ 1000000*edgeCost S P 1
  · have hv := step 721 19 122 153962 107394602 (12209/100*edgeCost T P 1+47300*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hL,hR]
  have hL : 1000000*edgeCost S P 1 ≤ 864*edgeCost T P 1 := (lt_of_not_ge hR).le
  have hv := step 757 18 116 174140 128211980 (11629/100*edgeCost T P 1+53783*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
  linarith only [hv,h₀,h₂,hL]
theorem trace_forward (hp : P.IsPrime) (hd : dim P = 2) (ht : dim (jetIdeal P) = 1)
    (hi : dim (removeOne 3 P) = 2) : jetMass P ≤ edgeCost S P 1 := by
  have he := trace_area hp hd ht hi (.inl rfl)
  rwa [segment,←S_varied] at he
end Iris71.Geo
end
end
end Twice
