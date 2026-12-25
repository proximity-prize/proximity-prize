import ProximityPrize.SubmissionLower.Sky063

set_option Elab.async true

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasTraceBase71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
theorem mass_two_extra (hp : P.IsPrime) (hd : dim P = 3) (ht : dim (jetIdeal P) = 1) :
    jetMass P ≤ degreeG P := by
  have hm := jet_steps hp 3
  rw [first_base] at hm
  have hb : dim (base (n:=4) P) = 2 := by have := base_step (n:=4) hp;omega
  have he : base (n:=3) (base (n:=4) P) = jetIdeal P := by rw [←first_base,extra_base]
  have hp' : (base (n:=4) P).IsPrime := hp.comap _
  have h₁ := cylinder_bound (n:=3) hp' (by rw [he,hb,ht])
    (l:=[jetBox]) (by simpa [ProperList] using jet_box_good) (by rw [he,ht];rfl)
  rw [he,List.map_cons,List.map_nil] at h₁
  have hl : ProperList [ray Ω 3,carry (incl Ω 3) jetBox] := by
    apply ProperList.cons
    · simpa [ProperList] using carry_good (incl Ω 3) jet_box_good
    exact varied_good _
  have h₂ := cylinder_bound (n:=4) hp (by rw [hd,hb]) hl (by rw [hb];rfl)
  have hs := carry_ray 3
  rw [projectVar_s,segment,←S_varied] at hs
  have hy := carry_jet 3
  rw [projectVar_s] at hy
  rw [List.map_cons,List.map_cons,List.map_nil,hs,hy,show ray Ω 4 = T from T_varied.symm] at h₂
  have hv : mixed P [T,S,«Y»] = mixed P [«Y»,S,T] :=
    mixed_perm ((repeat_pair S_good jet_good).cons T_good) hd.le
      (((List.Perm.swap «Y» S []).cons T).trans ((List.Perm.swap «Y» T [S]).trans
        ((List.Perm.swap S T []).cons «Y»)))
  rw [jetMass,ht,deg,ht,List.replicate_one,pow_one,degreeG,←hv]
  exact div_le_div_of_nonneg_right (h₁.trans h₂) (by norm_num)
theorem Fast.jet_min (hf : Fast N C p P) (ht : dim (jetIdeal P) = 1) (hs : Nonconstant P 3) :
    431 * jetMass P ≤ area5 P 3 := by
  have h := mass_two_extra hf.prime hf.dimP ht
  obtain ⟨h₁,h₂⟩ := edge_three hf.prime hf.dimP hs
  norm_num [Dual.A,Dual.B] at h₁ h₂
  linarith only [h₁,h₂,h,jetMass_nn P]
end Iris71.Geo
end
end

/- AtlasOthers71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
theorem two_one (hv : TwoLight P) : OneLight P := by
  by_contra hn
  obtain ⟨F,hF,H,_,hh⟩ := hv
  obtain ⟨h₀,h₁⟩ := one_free hn hF
  exact hh (P.sub_mem (P.mul_mem_right _ h₀) (P.mul_mem_right _ h₁))
theorem jet_low_dim (hp : P.IsPrime) (hv : Nonconstant P 0) (hm : P ≤ stamp g w₀ z₀) :
    1 ≤ dim (jetIdeal P) := by
  have ht : (jetIdeal P).IsPrime := hp.comap _
  have hs : (jetIdeal (stamp g w₀ z₀)).IsPrime := (stamp_prime ..).comap _
  by_contra! hd
  have he := prime_eq_of_dim ht hs.ne_top (Ideal.comap_mono hm) (by omega)
  let f : JetRing := MvPolynomial.X 0 - MvPolynomial.C (point g w₀ z₀ 0)
  have hw (D₀ : Ideal R) : f ∈ jetIdeal D₀ ↔ shiftCoord 0 (point g w₀ z₀) ∈ D₀ := by
    rw [jetIdeal,Ideal.mem_comap]
    unfold f
    rw [map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
    rfl
  exact hv _ ((hw P).mp (he.symm ▸ (hw _).mpr (shiftCoord_in _ _)))
def extra3 (P : Ideal R) : ℚ :=
  6700000 * area5 P 3 + if OneLight P then 825000000 * area5 P 3 else 0
theorem Fast.others (hf : Fast N C p P) (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (pk : Packet g w₀ Δ h) (ht : Tuning c h) (hs : Γ ⊆ Δ) (hz : On g w₀ P Γ)
    (hb : ¬ ∃ axis, Parent P axis) : (Γ.card:ℚ) ≤ extra3 P := by
  have h₀ := area5_floor hf.prime hf.dimP
  have h₁ : 0 ≤ area5 P 3 := by linarith only [h₀]
  have h₂ : 6700000 * area5 P 3 ≤ extra3 P := by
    unfold extra3
    split <;> linarith only [h₁]
  have h₃ : 1 ≤ extra3 P := by linarith only [h₀,h₂]
  by_cases hv : Nonconstant P 0
  case neg => exact (constant_value hz hv pk ht hs).trans h₃
  by_cases ha : Nonconstant P 3
  case neg => exact (single_s hz ha).trans h₃
  by_cases hj : dim (jetIdeal P) = 1
  · have h₄ := hf.jet_min hj ha
    have h₅ := hf.small ss sd
    have h₆ := jet_count pk ht.high hs hf.prime hj hz (by linarith only [h₄,h₅])
    linarith only [h₄,h₆,h₁,h₂]
  have hn : seedIdeal P ≠ ⊥ := fun he => hb (hf.is_parent ss sd he hv hj)
  have h₄ := hf.dependent_count ss sd hn ha hz
  have ho : OneLight P := by
    have hl := jet_dimension hf.prime
    have hd := hf.dimP
    have he : dim (jetIdeal P) = 2 ∨ dim (jetIdeal P) = 3 := by omega
    exact he.elim (hf.linked_light ss sd) (fun h => two_one (hf.axis_light ss sd h))
  rw [extra3,if_pos ho]
  linarith only [h₁,h₄]
theorem Survey.extra3_sum (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hl : ∀ P ∈ I₀, Fast N C p P) :
    (∑ P ∈ I₀, extra3 P) ≤ 202/100*Census.scale := by
  have hh := ss.small_total sd hl
  have hx := ss.small_light (I₀:=I₀.filter OneLight) sd
    (fun i hi => hl i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
  simp only [extra3,sum_add_distrib,←sum_filter,←mul_sum,Census.scale]
  linarith only [hh,hx]
end Iris71.Geo
end
end

/- AtlasLowerSide71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
theorem Late.line_others (hl : Late N C P 1 middle) (ss : Survey N G C E p tab)
    (sd : Schedule p c E) (pk : Packet g w₀ Δ h) (ht : Tuning c h) (hs : Γ ⊆ Δ)
    (hz : On g w₀ P Γ) (hb : ¬ Line P) : (Γ.card:ℚ) ≤ 61/10 * area5 P 1 := by
  have h₀ := area5_floor hl.prime hl.dimP
  have h₁ : 1 ≤ 61/10 * area5 P 1 := by linarith only [h₀]
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · exact le_trans (by simp) h₁
  by_cases hv : Nonconstant P 0
  case neg => exact (constant_value hz hv pk ht hs).trans h₁
  by_cases h₃ : Nonconstant P 3
  case neg => exact (single_s hz h₃).trans h₁
  by_cases h₄ : Nonconstant P 4
  case neg => exact (single_t hz h₄).trans h₁
  have hn : ¬TwoLight P := fun h => hb ⟨hl.prime,hl.dimP,hv,h₃,h₄,h⟩
  have hv' := jet_low_dim hl.prime hv (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hz z hz' _ h)
  have hd := le_antisymm ((jet_dimension hl.prime).1.trans hl.dimP.le) hv'
  have hu := jet_cost hl.prime hn (hl.dimP.trans hd.symm)
  rw [hl.dimP] at hu
  have h₂ : area5 P 1 ≤ 3388000000000 := by
    simpa using ss.late_lines (M:=id) (U₀:={P}) sd Function.injective_id.injOn (by simpa using hl)
  norm_num [p7000] at hu
  have hc := jet_count pk ht.high hs hl.prime hd hz (by linarith only [hu,h₂])
  linarith only [h₀,hu,hc]
theorem fixed_small (hf : Fixed F) (hx : staticFee slots F ≤ 11) : SmallFactor F := by
  rw [staticFee,area_formula] at hx
  have h₁ : (wt (jetF slots) F:ℚ) ≤ 88021 := by
    linarith only [hx,Nat.cast_nonneg (α:=ℚ) (wt (idxF slots) F)]
  have h₂ : (wt (idxF slots) F:ℚ) ≤ 28892 := by
    linarith only [hx,Nat.cast_nonneg (α:=ℚ) (wt (jetF slots) F)]
  apply (box_mem slots).mpr
  refine ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,fun i => ?_⟩
  rw [seed_wt]
  fin_cases i
  · exact hf.1.le.trans (Nat.zero_le _)
  exact hf.2.le.trans (Nat.zero_le _)
theorem jet_static (hp : P.IsPrime) (hd : dim (jetIdeal P) = 2)
    (hz : On g w₀ P Γ) (hs : Γ ⊆ Δ) (hx : jetMass P < 11)
    (hQ : StaticPrices Q g w₀ Δ) (hL : Q.L = 11) :
    (Γ.card:ℚ) ≤ Q.A * jetMass P ^ 3 * Census.scale := by
  obtain ⟨f,hf,he⟩ := prime_view hp jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  change Prime (fromJet f) at hf
  change jetIdeal P = Ideal.span {f} at he
  have hv : fromJet f ∈ P := by
    change f ∈ jetIdeal P
    rw [he];exact Ideal.mem_span_singleton_self _
  have hn : f ≠ 0 := fun h => hf.ne_zero (by rw [h,map_zero])
  have hh : jetMass P = staticFee slots (fromJet f) := by
    rw [jetMass,deg,hd,he,List.replicate_succ,List.replicate_one,jet_area_eq hn];ring
  rw [hh] at hx ⊢
  exact hQ.2 _ hf (fixed_jet f) (fixed_small (fixed_jet f) hx.le) (by rw [hL];exact hx)
    Γ hs (fun z h => hz z h _ hv)
end Iris71.Geo
end
end

/- AtlasSideProbe71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
namespace Pane
variable (l₀)
theorem surface_probe (q : Weigh N G C) (hp : P.IsPrime) (hi : independent l₀.e P)
    (hd : dim P = 2) (h : OneLight P) : Nonempty (Probe N l₀.π (l₀.image P) 4 (C*G^2)) := by
  letI := (l₀.prime hp hi).comap l₀.π
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨i,hi',hw⟩ : ∃ i, pderiv i f ∉ P ∧ N.w i = C := by
    rcases hg with ht|ht
    · exact ⟨3,ht,q.first⟩
    · exact ⟨4,ht,q.second⟩
  have he : (univ.erase i).card = 4 := by simp
  have hc := l₀.center hp hi
  refine get_probe (u:=univ.erase i) l₀.direct (l₀.prime hp hi) q.valid ?_
    (fun j _ => q.high j) (by rw [he,hc,hd];decide) (r:=1) (by rw [hc];exact l₀.dimension hp hi) rfl ?_
  · apply exp_one (f:=f) N.bound
    · rwa [ker_geomPoint,hc]
    · rwa [ker_geomPoint,hc]
  erw [exp_erase N.w (mem_univ i)]
  rw [he,hc,hd,hw,show normalProduct N.w univ = 1 by simp [normalProduct],one_mul]
theorem surface_depth {M₁ : Ideal (MvPolynomial (Fin 4) (Generic 1))}
    (hp : P.IsPrime) (hi : independent l₀.e P) (hd : dim P = 2)
    (ht : Later N C P 1 z s b r) (a : ℚ)
    (hm : M₁.IsPrime) (h : M₁ < l₀.image P) (hu : dim M₁ < 4) :
    childFloor a z s r (dim M₁) ≤ height N l₀.π (unitC C) M₁ := by
  have hl := l₀.lift_strict hp hi h
  have hh := dim_strict (hm.comap l₀.π) hl hp.ne_top
  rw [hd,l₀.shift hm] at hh
  have h₀ : 2 ≤ dim M₁ := by omega
  interval_cases he : dim M₁
  · exact ht.2.2.1 _ (hm.comap _) hl (by rw [l₀.shift hm,he])
  exact ht.2.1 _ (hm.comap _) hl (by rw [l₀.shift hm,he])
theorem edge_eq (hp : P.IsPrime) (hi : independent l₀.e P) (hd : dim P = 2)
    (hw : wideBox = «Y» * l₀.v^l₀.m * l₀.u^n) (hs : mixed P [l₀.u,l₀.u] = 0) :
    deg (l₀.image P) l₀.D = 88024 * edgeCost l₀.u P 1 := by
  have he := l₀.dimension hp hi
  rw [hd] at he
  have hj : dim (l₀.image P) = 1 := Nat.succ.inj he
  have hf := jet_good.mul (l₀.gv.pow l₀.m)
  have hh := l₀.proj hp hi (L:=[«Y» * l₀.v^l₀.m]) (by simpa [ProperList] using hf) hd.le
  rw [deg,hj,D,l₀.frame,edgeCost,List.replicate_one,List.replicate_one,hw]
  rw [mixed_perm (repeat_pair l₀.gu (hf.mul (l₀.gu.pow n))) hd.le (List.Perm.swap ..),
    mixed_plus (L:=[l₀.u]) (by simpa [ProperList] using l₀.gu) hd.le hf l₀.gu,
    hs,mixed_perm (repeat_pair hf l₀.gu) hd.le (List.Perm.swap ..),hh,List.map_cons,List.map_nil]
  unfold image
  ring
end Pane
end Iris71.Geo
end
end

/- AtlasSideSite71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
def sideCost (l : Pane) (E : ℚ) (P : Ideal R) := edgeCost l.u P 1 / (4*l.β*Dual.V*E^2)
def sideRent (l : Pane) (E : ℚ) (P : Ideal R) := (middle-start)*sideCost l E P
structure Side (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters) (l : Pane) (P : Ideal R) : Prop where
  pick : Pick N C p P
  size : dim P = 2
  light : OneLight P
  free : independent l.e P
  edge : deg (l.image P) l.D = 88024 * edgeCost l.u P 1
theorem side_left (h : Pick N C p P) (hd : dim P = 2) (hs : Nonconstant P 3)
    (hh : OneLight P) : Side N C p firstPane P := by
  have hi : independent firstPane.e P := independent_slotsS h.prime hs
  exact ⟨h,hd,hh,hi,firstPane.edge_eq h.prime hi hd (n:=3042400) other_face (first_square h.prime hd hs)⟩
theorem side_right (h : Pick N C p P) (hd : dim P = 2) (hs : Nonconstant P 4)
    (hh : OneLight P) : Side N C p secondPane P := by
  have hi : independent secondPane.e P := independent_slotsT h.prime hs
  exact ⟨h,hd,hh,hi,secondPane.edge_eq h.prime hi hd (n:=262360) full_face (T_square h.prime hd hs)⟩
namespace Side
variable (q₀ : Side N C p l₀ P)
include q₀
theorem cost_nn (he : 0 < E) : 0 ≤ sideCost l₀ E P := by
  have := l₀.β_pos
  have := Dual.V_pos
  exact div_nonneg (edge_nn l₀.gu q₀.size) (by positivity)
theorem rent_nn (he : 0 < E) : 0 ≤ sideRent l₀ E P :=
  mul_nonneg (sub_nonneg.mpr start_lt.le) (q₀.cost_nn he)
theorem price_eq (hs : ScaleEq G C E) :
    sideCost l₀ E P * (l₀.W:ℚ) / unitC C ^ (4-1) * (↑(C*G^2:ℕ):ℚ) =
      deg (l₀.image P) l₀.D := by
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have he := hs.large
  have hb := l₀.β_pos
  have hv := Dual.V_pos
  rw [q₀.edge,l₀.W_expr,sideCost,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  field_simp
theorem site (q : Weigh N G C) (hs : ScaleEq G C E) (a : ℚ) :
    Site N l₀.π l₀.D (unitC C) l₀.W 4 (l₀.image P) (baseTime start Dual.gap 1)
      (sideCost l₀ E P) 1 (childFloor a start (val p.gap) (middle-start)) := by
  have ht := q₀.pick.later (by rw [q₀.size];decide) q₀.size.le q₀.pick.over_three
  rw [rankKid,q₀.size,show 2-1=1 from rfl] at ht
  have hp := q₀.pick.prime
  exact ⟨Nat.succ.inj ((l₀.dimension hp q₀.free).trans q₀.size),q₀.cost_nn hs.large,
    ⟨_,l₀.surface_probe q hp q₀.free q₀.size q₀.light,(q₀.price_eq hs).le⟩,
    (l₀.height_eq hp q₀.free).le.trans ht.1,fun _ => l₀.surface_depth hp q₀.free q₀.size ht a⟩
end Side
end Iris71.Geo
end
end

/- AtlasSideTotal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem side_pressure (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hf : Focus N l₀.π fourSlots (rest l₀.o limits) (unitC C) 4 tab)
    (hs : ∀ i ∈ I₀, Side N C p l₀ i) :
    Pressure tab start (val p.gap) Dual.gap (∑ i ∈ I₀, sideRent l₀ E i) :=
  hf.pressure (L:=l₀.image) (q:=sideCost l₀ E) (k:=fun _ => 1) (U:=I₀)
    (ℓ:=fun _ => middle-start) ss.recipe.gap Dual.gap_pos.le
    (fun i hi j hj he => (hs i hi).pick.antichain (hs j hj).pick
      (l₀.compare (hs i hi).pick.prime (hs i hi).free (hs j hj).pick.prime (hs j hj).free he))
    (fun i hi => (hs i hi).site ss.weights ss.scale)
    (fun _ _ => le_rfl) (fun _ _ => sub_nonneg.mpr start_lt.le)
    (fun _ _ => sd.upper middle_lt.le)
theorem side_total (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hf : Focus N l₀.π fourSlots (rest l₀.o limits) (unitC C) 4 tab)
    (hs : ∀ i ∈ I₀, Side N C p l₀ i) :
    (∑ i ∈ I₀, edgeCost l₀.u i 1) ≤ (7661/200)*(4*l₀.β*Dual.V*Dual.E₁^2)/(middle-start) := by
  have hh := sd.cap (side_pressure ss sd hf hs)
  simp only [sideRent,sideCost,←mul_sum,←sum_div,← mul_div_assoc] at hh
  have hu := (div_le_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num) l₀.β_pos) Dual.V_pos)
    (pow_pos ss.scale.large _))).mp hh
  rw [mul_comm] at hu
  apply (le_div_iff₀ (sub_pos.mpr start_lt)).mpr
  exact hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ss.scale.large.le sd.high _)
    (mul_pos (mul_pos (by norm_num) l₀.β_pos) Dual.V_pos).le) (by norm_num))
theorem side_first (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hs : ∀ i ∈ I₀, Side N C p firstPane i) :
    (∑ i ∈ I₀, edgeCost S i 1) ≤ 2835000 :=
  (side_total (l₀:=firstPane) ss sd ss.left hs).trans (by
    change (7661/200)*(4*Dual.B*Dual.V*Dual.E₁^2)/(middle-start) ≤ _
    norm_num [Dual.B,Dual.E₁,Dual.V,middle,start,Dual.val,Dual.unit,Certificate.rat])
theorem side_second (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hs : ∀ i ∈ I₀, Side N C p secondPane i) :
    (∑ i ∈ I₀, edgeCost T i 1) ≤ 32875000 :=
  (side_total (l₀:=secondPane) ss sd ss.right hs).trans (by
    change (7661/200)*(4*Dual.A*Dual.V*Dual.E₁^2)/(middle-start) ≤ _
    norm_num [Dual.A,Dual.E₁,Dual.V,middle,start,Dual.val,Dual.unit,Certificate.rat])
theorem side_main (ss : Survey N G C E p tab) (sd : Schedule p c E) (hd : dim P = 2) :
    13000000000 * edgeCost S P 1 ≤ sideRent firstPane E P * Census.scale := by
  have h₀ := edge_nn (d:=1) S_good hd
  have he := pow_le_pow_left₀ ss.scale.large.le sd.high 2
  have h₁ : 13000000000*(4*Dual.B*Dual.V*E^2) ≤ (middle-start)*Census.scale := by
    norm_num [Census.scale,middle,start,Dual.val,Dual.unit,Certificate.rat,Dual.B,Dual.V,Dual.E₁] at he ⊢
    linarith only [he]
  have hx := mul_le_mul_of_nonneg_right h₁ h₀
  have hy := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℚ)<4) Dual.B_pos)
    Dual.V_pos) (pow_pos ss.scale.large 2)
  change _ ≤ (middle-start)*(edgeCost S P 1/(4*Dual.B*Dual.V*E^2))*Census.scale
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hy]
  linarith only [hx]
end Iris71.Geo
end
end

/- AtlasSidePair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem Regular.joined (reg : Regular N C p g w₀ Γ Δ cut) (ss : Survey N G C E p tab)
    (sd : Schedule p c E) (hs : ∀ i ∈ I₀, Side N C p firstPane i)
    (hn : ∀ i ∈ I₀, ¬ Surface i) :
    Pressure tab start (val p.gap) Dual.gap
      (Regular.price N C E Δ cut + ∑ i ∈ I₀, sideRent firstPane E i) := by
  let J₀ := kids Δ cut
  let R₀ := J₀ ∪ I₀
  let ℓ (i : Ideal R) := if i ∈ I₀ then middle-start else activeTime N C (seating N C i)-start
  let y (i : Ideal R) := if i ∈ I₀ then sideCost firstPane E i else firstPane.cost E i (rankKid i)
  have he (i) (hi : i ∈ I₀) : rankKid i = 1 := by rw [rankKid,(hs i hi).size]
  have hdis : Disjoint J₀ I₀ := by
    apply Finset.disjoint_left.mpr
    intro i hi hx
    have h := reg.terminals.child i hi
    rw [he i hx] at h
    exact hn i hx ((h.resolve_left (by omega)).2)
  have hq (i) (hi : i ∈ R₀) : Pick N C p i ∧ independent firstPane.e i ∧ rankKid i ≤ 1 := by
    rcases mem_union.mp hi with h|h
    · have hh := reg.terminals.child i h
      exact ⟨(reg.kid h).1,firstPane.child_ind hh,hh.small⟩
    exact ⟨(hs i h).pick,(hs i h).free,(he i h).le⟩
  have hℓ (i) (hi : i ∈ R₀) : 0 ≤ ℓ i ∧ ℓ i ≤ val p.gap := by
    unfold ℓ
    split <;> rename_i h
    · exact ⟨sub_nonneg.mpr start_lt.le,sd.upper middle_lt.le⟩
    have ht := (mem_union.mp hi).resolve_right h
    exact ⟨sub_nonneg.mpr (start_lt.trans (reg.terminals.low i ht)).le,sd.upper (reg.terminals.high i ht)⟩
  have hh := ss.left.pressure (L:=firstPane.image) (U:=R₀) (k:=rankKid) («Z»:=start)
    (q:=y) (ℓ:=ℓ) ss.recipe.gap Dual.gap_pos.le
    (fun i hi j hj h => (hq i hi).1.antichain (hq j hj).1
      (firstPane.compare (hq i hi).1.prime (hq i hi).2.1 (hq j hj).1.prime (hq j hj).2.1 h))
    (by
      intro i hi a
      by_cases h : i ∈ I₀
      · simp only [ℓ,y,ite_eq_left h,he i h]
        exact (hs i h).site ss.weights ss.scale a
      simp only [ℓ,y,ite_eq_right h]
      have ht := (mem_union.mp hi).resolve_right h
      exact firstPane.site_child ss.weights ss.scale (reg.terminals.child i ht)
        (reg.terminals.later i ht) a)
    (fun i hi => (hq i hi).2.2) (fun i hi => (hℓ i hi).1) (fun i hi => (hℓ i hi).2)
  apply Eq.mp _ hh
  congr 1
  rw [show R₀ = J₀ ∪ I₀ from rfl,sum_union hdis]
  congr 1
  · apply sum_congr (show J₀ = kids Δ cut from rfl)
    intro i hi
    have hn := Finset.disjoint_left.mp hdis hi
    simp only [ℓ,y,ite_eq_right hn]
    rfl
  apply sum_congr rfl
  intro i hi
  simp only [ℓ,y,ite_eq_left hi,he i hi]
  rfl
end Iris71.Geo
end
end

/- AtlasSurplus71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
def CheapStatic (p : Parameters) : Prop := p.G.A ≤ 15295/10000000
theorem cheap_first : CheapStatic params880 := by
  change (cfg880G.A:ℚ) ≤ _
  norm_num [cfg880G]
theorem cheap_second : CheapStatic params1080 := by
  change (cfg1080G.A:ℚ) ≤ _
  norm_num [cfg1080G]
theorem Late.tiny (hl : Late N C P 2 middle) (ss : Survey N G C E p tab) (sd : Schedule p c E) :
    area5 P 2 ≤ 9440000000 := by
  simpa using ss.late_surfaces (M:=id) (U₀:={P}) sd Function.injective_id.injOn (by simpa using hl)
theorem Late.defective (hl : Late N C P 2 middle) (ss : Survey N G C E p tab)
    (sd : Schedule p c E) (hc : CheapStatic p) (hq : StaticPrices p.G g w₀ Δ)
    (hs : Γ ⊆ Δ) (hz : On g w₀ P Γ) (hd : dim (jetIdeal P) = 2) (hm : ¬ TwoLight P) :
    (Γ.card:ℚ) ≤ 14150 * area5 P 2 := by
  have h := jet_cost hl.prime hm (hl.dimP.trans hd.symm)
  rw [hl.dimP] at h
  norm_num [p7000] at h
  have hx := jetMass_nn P
  have he : jetMass P ≤ 4431/1000 := by linarith only [h,hl.tiny ss sd]
  have hv := jet_static hl.prime hd hz hs (by linarith only [he]) hq ss.recipe.L.1
  have ht : jetMass P ^ 3 ≤ (4431/1000)^2*jetMass P := by
    rw [show 3=2+1 from rfl,pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he _) hx
  have hu := mul_le_mul_of_nonneg_right (show p.G.A ≤ 15295/10000000 from hc) (pow_nonneg hx 3)
  norm_num [Census.scale] at hv
  linarith only [h,hx,ht,hu,hv]
theorem Late.still (hl : Late N C P 2 middle) (ss : Survey N G C E p tab)
    (sd : Schedule p c E) (pk : Packet g w₀ Δ h) (ht : Tuning c h) (hs : Γ ⊆ Δ)
    (hz : On g w₀ P Γ) (hd : dim (jetIdeal P) = 1) (hv : ¬ OneLight P) :
    (Γ.card:ℚ) ≤ 14150 * area5 P 2 := by
  have h₁ := seed_price (n:=p7000) hl.prime (by rw [hl.dimP,hd]) (.inr ⟨rfl,hv⟩)
  rw [hl.dimP] at h₁
  norm_num [p7000,Dual.B] at h₁
  have h₂ := jet_count pk ht.high hs hl.prime hd hz (by linarith only [h₁,hl.tiny ss sd])
  linarith only [h₁,h₂,jetMass_nn P]
end Iris71.Geo
end
end

/- AtlasSurplusCases71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
def includeSide (P : Ideal R) : Prop :=
  Nonconstant P 3 ∧ Nonconstant P 4 ∧ OneLight P
def bothFees (E : ℚ) (J : Ideal R) :=
  sideRent firstPane E J * Census.scale + 102958000 * edgeCost T J 1
def budgetSide (E : ℚ) (J : Ideal R) :=
  14150 * area5 J 2 + if includeSide J then bothFees E J else 0
theorem budgetSide_le (he : 0 < E) (hd : dim P = 2) :
    14150 * area5 P 2 ≤ budgetSide E P := by
  have h₁ := edge_nn (d:=1) S_good hd
  have h₂ := edge_nn (d:=1) T_good hd
  have h₃ := sub_pos.mpr start_lt
  have h₄ := Dual.B_pos
  have h₅ := Dual.V_pos
  unfold budgetSide
  split
  · apply le_add_of_nonneg_right
    change 0 ≤ (middle-start)*(edgeCost S P 1/(4*Dual.B*Dual.V*E^2))*1000000000000000+
      102958000 * edgeCost T P 1
    positivity
  rw [add_zero]
theorem Late.surplus (hl : Late N C P 2 middle) (ss : Survey N G C E p tab)
    (sd : Schedule p c E) (hc : CheapStatic p) (hq : StaticPrices p.G g w₀ Δ)
    (pk : Packet g w₀ Δ h) (ht : Tuning c h) (hs : Γ ⊆ Δ) (hz : On g w₀ P Γ)
    (hb : ¬ Surface P) (h₅ : includeSide P → edgeCost S P 1 ≤ 2835000)
    (h₆ : includeSide P → edgeCost T P 1 ≤ 32875000) :
    (Γ.card:ℚ) ≤ budgetSide E P := by
  have h₀ := area5_floor hl.prime hl.dimP
  have h₁ := budgetSide_le ss.scale.large hl.dimP
  have h₂ : 1 ≤ budgetSide E P := by linarith only [h₀,h₁]
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · exact le_trans (by simp) h₂
  by_cases hv : Nonconstant P 0
  case neg => exact (constant_value hz hv pk ht hs).trans h₂
  by_cases h₃ : Nonconstant P 3
  case neg => exact (single_s hz h₃).trans h₂
  by_cases h₄ : Nonconstant P 4
  case neg => exact (single_t hz h₄).trans h₂
  have he := jet_low_dim hl.prime hv (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hz z hz' _ h)
  have hj := (jet_dimension hl.prime).1.trans hl.dimP.le
  have ht' := edge_nn (d:=1) T_good hl.dimP
  have hs' := edge_nn (d:=1) S_good hl.dimP
  have h₇ := side_main ss sd hl.dimP
  by_cases hh : TwoLight P
  · have hn : seedIdeal P ≠ ⊥ := fun h => hb ⟨hl.prime,hl.dimP,h,hv,hh⟩
    have hu := hl.dependent_count ss sd hn hh h₃ hz
    rw [budgetSide,ite_eq_left (show includeSide P from ⟨h₃,h₄,two_one hh⟩),bothFees]
    linarith only [hu,h₇,ht',h₀]
  by_cases hf : dim (jetIdeal P) = 2
  · exact (hl.defective ss sd hc hq hs hz hf hh).trans h₁
  have h₈ : dim (jetIdeal P) = 1 := by omega
  by_cases hL : OneLight P
  case neg => exact (hl.still ss sd pk ht hs hz h₈ hL).trans h₁
  have hi : includeSide P := ⟨h₃,h₄,hL⟩
  rw [budgetSide,ite_eq_left hi,bothFees]
  by_cases hI : dim (removeOne 3 P) = 2
  · have hv' := trace_forward hl.prime hl.dimP h₈ hI
    have hu := jet_count_four pk ht.high hs hl.prime h₈ hz (hv'.trans ((h₅ hi).trans (by norm_num)))
    linarith only [hu,h₇,hv',ht',h₀,hs']
  have hu := reverse_fee pk ht.high hs hl.prime hl.dimP h₈ hI hz (h₆ hi)
  linarith only [hu,h₇,hs',h₀]
end Iris71.Geo
end
end

/- AtlasSurplusSum71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
def supplement (I₀ : Finset (Ideal R)) := I₀.filter includeSide
structure Irregular (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters) (I₀ : Finset (Ideal R)) : Prop where
  pick : ∀ J ∈ I₀, Pick N C p J
  dimP : ∀ J ∈ I₀, dim J = 2
  non : ∀ J ∈ I₀, ¬ Surface J
namespace Irregular
variable (q₀ : Irregular N C p I₀)
include q₀
theorem left (h : J ∈ supplement I₀) : Side N C p firstPane J := by
  obtain ⟨h,hs,hv,ht⟩ := mem_filter.mp h
  exact side_left (q₀.pick J h) (q₀.dimP J h) hs ht
theorem right (h : J ∈ supplement I₀) : Side N C p secondPane J := by
  obtain ⟨h,hs,hv,ht⟩ := mem_filter.mp h
  exact side_right (q₀.pick J h) (q₀.dimP J h) hv ht
theorem late (sd : Schedule p c E) (h : J ∈ I₀) : Late N C J 2 middle := by
  have he := (q₀.pick J h).late sd (q₀.dimP J h).le
  rwa [q₀.dimP J h] at he
theorem joint (reg : Regular N C p g w₀ Γ Δ cut) (ss : Survey N G C E p tab)
    (sd : Schedule p c E) :
    Pressure tab start (val p.gap) Dual.gap
      (Regular.price N C E Δ cut + ∑ i ∈ supplement I₀, sideRent firstPane E i) :=
  reg.joined ss sd (fun _ h => q₀.left h) (fun i h => q₀.non i (mem_filter.mp h).1)
theorem toll (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hc : CheapStatic p) (hq : StaticPrices p.G g w₀ Γ)
    (pk : Packet g w₀ Γ h) (ht : Tuning c h)
    (hs : ∀ J ∈ I₀, f J ⊆ Γ) (hz : ∀ J ∈ I₀, On g w₀ J (f J)) :
    (∑ J ∈ I₀, ((f J).card:ℚ)) ≤ (∑ i ∈ supplement I₀, sideRent firstPane E i) * Census.scale +
      353/100*Census.scale := by
  have hx := side_first (I₀:=supplement I₀) ss sd (fun _ h => q₀.left h)
  have hy := side_second (I₀:=supplement I₀) ss sd (fun _ h => q₀.right h)
  have he := ss.late_surfaces (M:=id) (U₀:=I₀) sd Function.injective_id.injOn
    (fun i h => q₀.late sd h)
  have hs' (J) (hJ : J ∈ I₀) (hi : includeSide J) : J ∈ supplement I₀ := mem_filter.mpr ⟨hJ,hi⟩
  have hh : (∑ J ∈ I₀, ((f J).card:ℚ)) ≤ ∑ J ∈ I₀, budgetSide E J := by
    apply sum_le_sum
    intro i hi
    apply (q₀.late sd hi).surplus ss sd hc hq pk ht (hs i hi) (hz i hi) (q₀.non i hi)
    · exact fun h => (single_le_sum
        (f:=fun J => edgeCost S J 1)
        (fun j hj => edge_nn S_good (q₀.left hj).size) (hs' i hi h)).trans hx
    exact fun h => (single_le_sum
        (f:=fun J => edgeCost T J 1)
        (fun j hj => edge_nn T_good (q₀.right hj).size) (hs' i hi h)).trans hy
  simp only [budgetSide,sum_add_distrib,←sum_filter,bothFees,←mul_sum,←sum_mul] at hh
  unfold supplement at hy ⊢
  simp only [id_eq] at he
  unfold Census.scale at hh ⊢
  linarith only [hh,hy,he]
end Irregular
end Iris71.Geo
end
end

/- AtlasCollectSide71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
def badOwner (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) :=
  P ≠ ⊥ ∧ ¬ Parent P (isAxis P)
def drops (N : Net Ω (Fin 5)) (C : ℕ) (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => badOwner N C (home N C cut z)
def failsLine (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => dim (cut z) = 1 ∧ ¬Line (cut z)
def failsSurface (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => dim (cut z) = 2 ∧ ¬Surface (cut z)
def pointsOnly (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => dim (cut z) = 0
def divOnly (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => dim (cut z) = 4
def keepOnly (N : Net Ω (Fin 5)) (C : ℕ) (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => Usable N C (cut z)
namespace Selection
variable (sel : Selection N C p g w₀ Γ cut)
include sel
theorem keep : Regular N C p g w₀ Γ (keepOnly N C Γ cut) cut :=
  ⟨sel,Finset.filter_subset ..,fun _ h => (mem_filter.mp h).2⟩
theorem dropped (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (pk : Packet g w₀ Γ h) (ht : Tuning c h) :
    ((drops N C Γ cut).card:ℚ) ≤ 202/100*Census.scale := by
  let B₀ := drops N C Γ cut
  let R₀ := B₀.image (home N C cut)
  have hh (P) (hP : P ∈ R₀) : Fast N C p P ∧ ¬∃ axis, Parent P axis := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hne,hbad⟩ := mem_filter.mp hz
    have h₀ := seated N C (cut z)
    obtain ⟨hp,hd,hv⟩ := h₀.real hne
    refine ⟨⟨hp,hd,hv,(h₀.early (sel.has z hz) hne).2⟩,?_⟩
    rintro ⟨axis,h⟩
    exact hbad (by rw [h.axis_eq];exact h)
  rw [← fiber_sum (I₀:=R₀) B₀ (home N C cut) (fun i hi => mem_image_of_mem _ hi)]
  refine le_trans (sum_le_sum ?_) (ss.extra3_sum sd (fun i hi => (hh i hi).1))
  intro P hP
  apply (hh P hP).1.others ss sd pk ht _ _ (hh P hP).2
  · exact fun _ hz => (mem_filter.mp (fiber_mem.mp hz).1).1
  intro z hz f hf
  obtain ⟨hz,he⟩ := fiber_mem.mp hz
  rw [←he] at hf
  exact sel.onMark z (mem_filter.mp hz).1 ((seated N C (cut z)).cover hf)
theorem isolated (ss : Survey N G C E p tab) (sd : Schedule p c E) :
    ((pointsOnly Γ cut).card:ℚ) ≤ 583/100*Census.scale := by
  apply ss.points sd (g:=g) (w₀:=w₀)
  intro z hz
  obtain ⟨hz,hd⟩ := mem_filter.mp hz
  have h := sel.has z hz
  have he := prime_eq_of_dim h.prime (stamp_prime g w₀ z).ne_top (sel.onMark z hz)
    (by rw [hd];exact Nat.zero_le _)
  have ht := h.late sd (by omega)
  rwa [hd,he] at ht
end Selection
end Iris71.Geo
end
end

/- AtlasMarkSide71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
namespace Selection
variable (sel : Selection N C p g w₀ Γ cut)
include sel
theorem lines (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (pk : Packet g w₀ Γ h) (ht : Tuning c h) :
    ((failsLine Γ cut).card:ℚ) ≤ 3/100*Census.scale := by
  let B₀ := failsLine Γ cut
  let R₀ := B₀.image cut
  have hh (P) (hP : P ∈ R₀) : Late N C P 1 middle ∧ ¬Line P := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hd,hb⟩ := mem_filter.mp hz
    have h := (sel.has z hz).late sd (by omega)
    rw [hd] at h
    exact ⟨h,hb⟩
  have hl := ss.late_lines sd (M:=id) (U₀:=R₀) Function.injective_id.injOn (fun i hi => (hh i hi).1)
  rw [←fiber_sum (I₀:=R₀) B₀ cut (fun i hi => mem_image_of_mem _ hi)]
  have hs : B₀ ⊆ Γ := Finset.filter_subset ..
  calc
    _ ≤ ∑ i ∈ R₀, 61/10 * area5 i 1 := sum_le_sum fun i hi =>
      (hh i hi).1.line_others ss sd pk ht (fun _ hz => hs (fiber_mem.mp hz).1)
        (sel.fiber_on hs) (hh i hi).2
    _ ≤ _ := by rw [←mul_sum,Census.scale];simp only [id_eq] at hl;linarith only [hl]
theorem irregular : Irregular N C p ((failsSurface Γ cut).image cut) := by
  have hh (P) (hP : P ∈ (failsSurface Γ cut).image cut) :
      Pick N C p P ∧ dim P = 2 ∧ ¬Surface P := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hd,hb⟩ := mem_filter.mp hz
    exact ⟨sel.has z hz,hd,hb⟩
  exact ⟨fun i h => (hh i h).1,fun i h => (hh i h).2.1,fun i h => (hh i h).2.2⟩
theorem surfaces (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hc : CheapStatic p) (hq : StaticPrices p.G g w₀ Γ) (pk : Packet g w₀ Γ h) (ht : Tuning c h) :
    ((failsSurface Γ cut).card:ℚ) ≤
      (∑ i ∈ supplement ((failsSurface Γ cut).image cut), sideRent firstPane E i) * Census.scale +
      353/100*Census.scale := by
  let B₀ := failsSurface Γ cut
  have hs : B₀ ⊆ Γ := Finset.filter_subset ..
  rw [←fiber_sum (I₀:=B₀.image cut) B₀ cut (fun i hi => mem_image_of_mem _ hi)]
  exact sel.irregular.toll ss sd hc hq pk ht (fun _ _ _ hz => hs (fiber_mem.mp hz).1)
    (fun _ _ => sel.fiber_on hs)
theorem cover : (Γ.card:ℚ) ≤ (keepOnly N C Γ cut).card + (divOnly Γ cut).card +
    (drops N C Γ cut).card + (pointsOnly Γ cut).card +
    (failsLine Γ cut).card + ((failsSurface Γ cut).card:ℚ) := by
  have hc : Γ ⊆ keepOnly N C Γ cut ∪ (divOnly Γ cut ∪ (drops N C Γ cut ∪
      (pointsOnly Γ cut ∪ (failsLine Γ cut ∪ failsSurface Γ cut)))) := by
    intro z hz
    simp only [keepOnly,divOnly,drops,pointsOnly,failsLine,failsSurface,mem_union,mem_filter,hz,true_and]
    by_cases ht : dim (cut z) = 4
    · exact .inr (.inl ht)
    by_cases hb : badOwner N C (home N C cut z)
    · exact .inr (.inr (.inl hb))
    by_cases h₀ : dim (cut z) = 0
    · exact .inr (.inr (.inr (.inl h₀)))
    by_cases hl : dim (cut z) = 1 ∧ ¬Line (cut z)
    · exact .inr (.inr (.inr (.inr (.inl hl))))
    by_cases hs : dim (cut z) = 2 ∧ ¬Surface (cut z)
    · exact .inr (.inr (.inr (.inr (.inr hs))))
    have h₅ := (sel.has z hz).proper
    left
    refine ⟨by omega,by omega,?_,fun he => Classical.byContradiction fun h => hb ⟨he,h⟩⟩
    intro hd
    have hh : dim (cut z) = 1 ∨ dim (cut z) = 2 := by omega
    rcases hh with hh|hh
    · exact .inl ⟨by rw [rankKid,hh],Classical.byContradiction fun h => hl ⟨hh,h⟩⟩
    exact .inr ⟨by rw [rankKid,hh],Classical.byContradiction fun h => hs ⟨hh,h⟩⟩
  have hu := Finset.card_le_card hc
  have hv : Γ.card ≤ (keepOnly N C Γ cut).card + ((divOnly Γ cut).card +
      ((drops N C Γ cut).card + ((pointsOnly Γ cut).card +
      ((failsLine Γ cut).card + (failsSurface Γ cut).card)))) := by
    apply le_trans hu
    iterate 4
      apply le_trans (card_union_le _ _)
      apply Nat.add_le_add_left
    exact card_union_le _ _
  simp only [←add_assoc] at hv
  exact_mod_cast hv
end Selection
end Iris71.Geo
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasJoin71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
def DivCost (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters) (g : Decoders) (w₀ : K)
    (Γ : Finset K) (x : ℚ) : Prop :=
  ∀ cut : K → Ideal R, Selection N C p g w₀ Γ cut →
    ((divOnly Γ cut).card:ℚ) ≤ x * Census.scale
theorem Survey.account (ss : Survey N G C E p tab) (hd : Designed p) (sd : Schedule p c E)
    (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hl : c.late ≤ 10) (hc : CheapStatic p)
    (hz : ∀ z ∈ Γ, N.top (stamp g w₀ z) = 0)
    (hq : StaticPrices p.G g w₀ Γ) (hp : ParentPrices c D₁ E g w₀ Γ h)
    (hv : DivCost N C p g w₀ Γ x)
    (hy : 1437/100+x ≤ τ) :
    Accounted N C E p tab c D₁ Γ (τ*Census.scale) := by
  obtain ⟨cut,sel⟩ := selection (C:=C) p hz
  have hs := sel.irregular
  refine sel.keep.finish ss hd sd pk ht hl hq hp ?_ (hs.joint sel.keep ss sd)
    (cost:=(1141/100+x)*Census.scale) ?_ ?_
  · exact sum_nonneg fun i hi => (hs.left hi).rent_nn ss.scale.large
  · linarith only [sel.cover,sel.isolated ss sd,sel.lines ss sd pk ht,sel.dropped ss sd pk ht,
      sel.surfaces ss sd hc hq pk ht,hv cut sel]
  unfold Census.scale
  linarith only [hy]
def Laws (p : Parameters) (c : Phase) (D₁ : Catalog) (E : ℚ) : Prop :=
  ∀ {g w₀ Γ h}, Packet g w₀ Γ h → Tuning c h → (c.L₀ ≤ 37896 ∨ 1486 ≤ h) →
    StaticPrices p.G g w₀ Γ ∧ ParentPrices c D₁ E g w₀ Γ h
def FirstDiv : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 931 ≤ h) (hi : h ≤ 5349), h ≤ 1485 →
    DivCost ((scale_first lo hi).net g w Γ) (3*h*1000) params880 g w Γ (464/100)
def SecondDiv : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 1486 ≤ h) (hi : h ≤ 5349),
    DivCost ((scale_second lo hi).net g w Γ) (3*h*27) params1080 g w Γ (1992/100)
open Iris71.Dual.Data
theorem all_high (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂)
    (a : FirstDiv) (b : SecondDiv) : GoalPacket7101.Exclude 931 5349 := by
  apply high_ranges
  · intro g w Γ h U₁ pk d lo hi hm
    have ht := tuning_first lo hm
    obtain ⟨hq,hp⟩ := l pk ht (Or.inl le_rfl)
    exact (first_survey d lo hi).account designed880 sched880 pk ht (by norm_num [Dual.first])
      cheap_first (fun _ hz => (scale_first lo hi).sample hz) hq hp (a pk d lo hi hm) (by norm_num)
  intro g w Γ h U₁ pk d lo hi
  have ht := tuning_second lo hi
  obtain ⟨hq,hp⟩ := l' pk ht (Or.inr lo)
  exact (second_survey d lo hi).account designed1080 sched1080 pk ht (by norm_num [Dual.second])
    cheap_second (fun _ hz => (scale_second lo hi).sample hz) hq hp (b pk d lo hi) (by norm_num)
end Iris71.Geo
end
end

/- AtlasDivCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Iris71.Certificate (Parameters)
open Iris71.Certificate.Data
variable {p : Parameters} {cut : K → Ideal R} {Δ : Finset K}
def LightPrice (g : Decoders) (w₀ : K) (Γ : Finset K) :=
  ∀ Δ ⊆ Γ, ∀ F : R, F ≠ 0 → Slim F → (∀ z ∈ Δ, MvPolynomial.aeval (point g w₀ z) F = 0) →
    (Δ.card:ℚ) ≤ (3623/1000)*Census.scale
theorem Roots.fixed_count (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Tight N t G C)
    (sel : Selection N C p g w₀ Γ cut) (hs₀ : Δ ⊆ Γ) (hm : ∀ z ∈ Δ, cut z ∈ A₀)
    (hf : ∀ P ∈ A₀, Fixed (φ P)) (hq : StaticPrices p.G g w₀ Γ) (hl : p.G.L = 11)
    (ha : 0 ≤ p.G.A) : (Δ.card:ℚ) ≤ p.G.A*(804357/1000)*Census.scale := by
  have hx := hs.stationary he th
  rw [hs.total] at hx
  have hh (P : Ideal R) (_hP : P ∈ A₀) : 0 ≤ staticFee slots (φ P) := area_pos _ _
  rw [← fiber_sum Δ cut hm]
  calc
    _ ≤ ∑ P ∈ A₀, (p.G.A * (8649/100) * staticFee slots (φ P) * Census.scale) := by
      refine sum_le_sum fun P hP => ?_
      have hz := hh P hP
      have hb := (single_le_sum hh hP).trans_lt hx
      have hsmall := (he _ hP).small th (hs.span _ hP)
      have he' : φ P ∈ P := by
        have he'' : φ P ∈ Ideal.span ({φ P}:Set R) := Ideal.subset_span (Set.mem_singleton _)
        rwa [← hs.span _ hP] at he''
      refine (hq.2 _ (hs.prime _ hP) (hf _ hP) hsmall (by rw [hl];exact hb.trans (by norm_num)) _
        ((filter_subset _ Δ).trans hs₀) (fun z hz => sel.fiber_on hs₀ z hz _ he')).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by norm_num [Census.scale])
      rw [pow_succ,mul_assoc]
      exact mul_le_mul le_rfl (mul_le_mul_of_nonneg_right (by nlinarith) hz)
        (by positivity) ha
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      unfold Census.scale
      linarith only [mul_le_mul_of_nonneg_left hx.le ha]
theorem Roots.moving_count (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Tight N t G C)
    (sel : Selection N C p g w₀ Γ cut) (hs₀ : Δ ⊆ Γ) (hm : ∀ z ∈ Δ, cut z ∈ A₀)
    (hf : ∀ P ∈ A₀, ¬ Fixed (φ P)) (hq : LightPrice g w₀ Γ) :
    (Δ.card:ℚ) ≤ (3623/1000)*Census.scale := by
  refine hq Δ hs₀ _ hs.prod_ne (hs.travel he th hf) ?_
  intro z hz
  apply sel.onMark z (hs₀ hz)
  have hp := hm z hz
  have hd : (∏ P ∈ A₀, φ P) ∈ Ideal.span ({φ (cut z)} : Set R) :=
    Ideal.mem_span_singleton.mpr (dvd_prod_of_mem _ hp)
  rwa [← hs.span _ hp] at hd
theorem priced (th : Tight N (gate p*unitC C) G C) (hq : StaticPrices p.G g w₀ Γ)
    (hl : p.G.L = 11) (ha : 0 ≤ p.G.A) (hb : LightPrice g w₀ Γ)
    (hx : p.G.A*(804357/1000)+3623/1000 ≤ x) : DivCost N C p g w₀ Γ x := by
  intro cut sel
  let S₀ := divOnly Γ cut
  let I₀ := S₀.image cut
  have hs : S₀ ⊆ Γ := filter_subset _ _
  have he (P : Ideal R) (hP : P ∈ I₀) : Early N (gate p*unitC C) P := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hP
    have h := sel.has _ (hs hv)
    have hd := (mem_filter.mp hv).2
    have hb := h.small
    rw [cutoff,ite_eq_left hd] at hb
    exact ⟨h.prime,hd,(div_le_iff₀ (by unfold Atlas71.Physical.factor;have := th.weights.pos;positivity)).mp hb⟩
  obtain ⟨φ,hφ⟩ := early_roots he
  let A₁ := I₀.filter (fun P => Fixed (φ P))
  let A₂ := I₀.filter (fun P => ¬Fixed (φ P))
  have hs₁ : A₁ ⊆ I₀ := filter_subset _ _
  have hs₂ : A₂ ⊆ I₀ := filter_subset _ _
  let f := fun z => Fixed (φ (cut z))
  have h₁ := (hφ.sub hs₁).fixed_count (fun _ h => he _ (hs₁ h)) th sel
    ((filter_subset f S₀).trans hs) (fun z hz => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    (fun _ h => (mem_filter.mp h).2) hq hl ha
  have h₂ := (hφ.sub hs₂).moving_count (fun _ h => he _ (hs₂ h)) th sel
    ((filter_subset (fun z => ¬ f z) S₀).trans hs) (fun z hz => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    (fun _ h => (mem_filter.mp h).2) hb
  have h₃ := add_le_add h₁ h₂
  rw [← Nat.cast_add,card_filter_add_card_filter_not] at h₃
  refine h₃.trans ?_
  unfold Census.scale
  linarith only [hx]
end DivisorBox
end Iris71.Geo
end
end

/- AtlasDivJoin71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Iris71.Certificate.Data Iris71.Dual.Data
def Slender : Prop :=
  ∀ {g w Γ h}, Packet g w Γ h → 931 ≤ h → h ≤ 5349 → LightPrice g w Γ
theorem first_cost (l : Laws params880 Dual.first catalog880 Dual.E₁) (sl : Slender) :
    FirstDiv := by
  intro g w Γ h U₁ pk d lo hi hm
  have th := tight d (scale_first lo hi) d.pattern_first (z:=gate params880)
    (by norm_num [gate,start,params880,Dual.val,Dual.unit,Certificate.rat])
    (by norm_num [gate,start,params880,Dual.val,Dual.unit,Certificate.rat]) (by decide)
  exact priced th (l pk (tuning_first lo hm) (Or.inl le_rfl)).1 rfl
    (by norm_num [params880,cfg880G]) (sl pk lo hi) (by norm_num [params880,cfg880G])
theorem second_cost (l : Laws params1080 Dual.second catalog1080 Dual.E₂) (sl : Slender) :
    SecondDiv := by
  intro g w Γ h U₁ pk d lo hi
  have th := tight d (scale_second lo hi) (d.pattern_second lo) (z:=gate params1080)
    (by norm_num [gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
    (by norm_num [gate,start,params1080,Dual.val,Dual.unit,Certificate.rat]) (by decide)
  exact priced th (l pk (tuning_second lo hi) (Or.inr lo)).1 rfl
    (by norm_num [params1080,cfg1080G]) (sl pk (by omega) hi) (by norm_num [params1080,cfg1080G])
theorem high (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂) (sl : Slender) :
    GoalPacket7101.Exclude 931 5349 :=
  all_high l l' (first_cost l sl) (second_cost l' sl)
end DivisorBox
end Iris71.Geo
end
end

/- AtlasDivOffset71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable {Δ : Finset K} {z₀ : K}
open Slope Flow
open Quartz71 (Law jetDegree Counts)
theorem extract_law (hn : F ≠ 0) (hs : Slim F)
    (hz : ∀ z ∈ Δ, aeval (point g w₀ z) F = 0) :
    ∃ G : Law, G ≠ 0 ∧ jetDegree G ≤ wt (jetF slots) F ∧
      degreeOf 1 G ≤ wt (idxF slots) F ∧ degreeOf 2 G ≤ wt (seedF slots 0) F ∧
      degreeOf 3 G ≤ wt (seedF slots 1) F ∧ Counts g Δ G := by
  obtain ⟨H,l⟩ := choose_lift hn
  have hd (i : Fin 5) : degreeOf i (includeRaw H) ≤ degreeOf i F :=
    degreeOf_le_iff.mpr fun m hm => degreeOf_le_iff.mp le_rfl m (l.small hm)
  have hv : degreeOf 1 F ≤ wt (idxF slots) F := by
    apply degreeOf_le_iff.mpr
    intro m hm
    exact (Nat.le_add_right _ (2*m 2)).trans (Finset.le_sup (f:=idxF slots) hm)
  have hw : degreeOf 2 H = 0 := by
    rw [← raw_var]
    apply Nat.eq_zero_of_le_zero
    apply (hd 2).trans
    apply degreeOf_le_iff.mpr
    intro m hm
    have he : m 1 + 2*m 2 ≤ 1 := (Finset.le_sup (f:=idxF slots) hm).trans hs.y
    omega
  obtain ⟨G,hG⟩ := physical_pre hw
  have hg : G ≠ 0 := by
    intro hh
    exact l.ne (by rw [← hG,hh,map_zero])
  refine ⟨offset (moveSeeds w₀) G,(map_ne_zero_iff _ (translate (moveSeeds w₀)).injective).mpr hg,
    ?_,?_,?_,?_,?_⟩
  · rw [offset_width,← embed_width,hG]
    exact Finset.sup_mono l.small
  · rw [offset_degree,← embed_degree,hG]
    exact (hd 1).trans hv
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 3
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 4
  intro z hz'
  apply coeffIn.injective
  rw [← embed_eval,hG,raw_eval,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
end DivisorBox
end Iris71.Geo
end
end

/- AtlasSlender71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable {Δ : Finset K} {z₀ : K}
open Quartz71 (Law jetDegree Counts Input seedDegree)
open Iris71.Certificate.Data Iris71.Dual.Data
def Four : Prop :=
  ∀ {r : I → K} {g : Decoders} {Γ Δ : Finset K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
    {w₀ : K} {q : Law},
    Input r g Γ B₁ V₁ J a w₀ → (∃ h ≤ 5349, Packet g w₀ Γ h) → Δ ⊆ Γ → q ≠ 0 → jetDegree q ≤ 4 →
    degreeOf 1 q ≤ 1 → degreeOf 2 q ≤ 300 → degreeOf 3 q ≤ 5 → Counts g Δ q →
    Δ.card ≤ 3623000000000000
theorem slender (h4 : Four) : Slender := by
  intro g w Γ h pk lo hi Δ hs F hn ht hz
  obtain ⟨r,B₁,V₁,J,a,hI,_⟩ := pk.input lo hi
  obtain ⟨q,hq,hx,hy,ha,hb,hc⟩ := extract_law hn ht hz
  have hu := ha.trans ht.a
  have hv := hb.trans ht.b
  suffices Δ.card ≤ 3623000000000000 by
    rw [show (3623/1000)*Census.scale = 3623000000000000 by norm_num [Census.scale]]
    exact_mod_cast this
  by_cases h₀ : wt (idxF slots) F = 0
  · have hE : seedDegree q ≤ 63921222997 := by unfold seedDegree Soft.Twist.p;omega
    have h₁ := hI.value_small hs hq ((Quartz71.degree0_jetDegree q).trans (hx.trans ht.x))
      (Nat.eq_zero_of_le_zero (hy.trans h₀.le)) (hu.trans_lt (by decide)) hE
      (by decide) (by decide) hc
    omega
  rcases ht.rate (Nat.pos_of_ne_zero h₀) with h3|⟨hx',hb'⟩
  · exact (hI.general_cubic30 hs hq (hx.trans h3) (hy.trans ht.y)
      (hu.trans (by decide)) (hv.trans (by decide)) hc).trans (by decide)
  exact h4 hI ⟨_,hi,pk⟩ hs hq (hx.trans hx') (hy.trans ht.y) hu (hb.trans hb') hc
theorem high_four (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂) (q : Four) : GoalPacket7101.Exclude 931 5349 :=
  high l l' (slender q)
end DivisorBox
end Iris71.Geo
end
end
end
