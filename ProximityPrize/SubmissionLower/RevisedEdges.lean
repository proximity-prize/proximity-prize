import ProximityPrize.SubmissionLower.RevisedBases
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
/- AtlasGraphPower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
theorem power_colon (h : NZ P F) (n : ℕ) :
    (P ⊔ Ideal.span {F^(n+1)}).colon {F} = P ⊔ Ideal.span {F^n} := by
  ext x
  rw [Submodule.mem_colon_singleton]
  constructor
  · intro hx
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hv
    have hu' : x-y*F^n ∈ P := by
      apply h
      rw [show F*(x-y*F^n) = u by rw [pow_succ] at he;linear_combination -he]
      exact hu
    simpa using Submodule.add_mem_sup hu' (Ideal.mem_span_singleton'.mpr ⟨y,rfl⟩ : y*F^n ∈ Ideal.span {F^n})
  intro hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hv
  rw [smul_eq_mul,add_mul,mul_assoc,← pow_succ]
  exact Submodule.add_mem_sup (P.mul_mem_right _ hu) (Ideal.mem_span_singleton'.mpr ⟨y,rfl⟩)
theorem power_nested (P : Ideal R) (F : R) (n : ℕ) :
    P ⊔ Ideal.span {F^(n+1)} ⊔ Ideal.span {F} = P ⊔ Ideal.span {F} := by
  rw [sup_assoc]
  congr 1
  apply sup_eq_right.mpr
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  rw [pow_succ]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self F)
theorem power_lower (hf : NZ P F) (hl : ProperList L) (hd : dim P ≤ L.length+1) (hn : 0 < n) :
    (n:ℚ) * mixed (P ⊔ Ideal.span {F}) L ≤ mixed (P ⊔ Ideal.span {F^n}) L := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hh := symbol_split hl ((hf.pow (n+1)).cut_dim hd) F
    rw [power_colon hf,power_nested] at hh
    have he : mixed (P ⊔ Ideal.span {F}) L + mixed (P ⊔ Ideal.span {F^n}) L ≤
        mixed (P ⊔ Ideal.span {F^(n+1)}) L := by
      unfold mixed
      exact_mod_cast hh
    push_cast
    linarith only [he,ih]
theorem power_compare (hf : NZ P F) (hl : ProperList L) (hd : dim P ≤ L.length+1)
    (hn : 0 < n) (h : F^n-H ∈ P) (hu : Good U) (hv : H ∈ U) :
    (n:ℚ) * mixed (P ⊔ Ideal.span {F}) L ≤ mixed P (U::L) := by
  have hq : NZ P H := by
    intro x hx
    apply hf.pow n
    have hx' := P.mul_mem_right x h
    rw [sub_mul] at hx'
    simpa using P.add_mem hx' hx
  have hh : P ⊔ Ideal.span {F^n} = P ⊔ Ideal.span {H} := by
    apply le_antisymm <;> apply sup_le le_sup_left <;> apply Ideal.span_le.mpr <;>
      apply Set.singleton_subset_iff.mpr
    · simpa using Submodule.add_mem_sup h (Ideal.mem_span_singleton_self H)
    simpa using Submodule.add_mem_sup (P.neg_mem h) (Ideal.mem_span_singleton_self (F^n))
  refine (power_lower hf hl hd hn).trans ?_
  rw [hh]
  exact hq.mixed_cut hl hd hu hv
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasGraphFloor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
theorem solid_standard (hp : P ≠ ⊤) (hd : dim P = d) :
    (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω) ≤ area5 P d := by
  have h := degree_power_sub P (full_simplex 14448 le_rfl)
  rw [hd] at h
  rw [div_pow,div_mul_eq_mul_div,area5]
  exact div_le_div_of_nonneg_right h (by positivity)
theorem solid_floor (hp : P ≠ ⊤) (hd : dim P = d) :
    (14448/88024:ℚ)^d ≤ area5 P d := by
  let D := standard (Fin 5) Ω
  have hh : 0 < deg P D := deg_positive hp (standard_good ..) (standard_ample _ _)
  have h : 1 ≤ deg P D := by
    unfold deg mixed at hh ⊢
    have hcast : (0:ℤ) < symbol P (List.replicate (dim P) D) := by exact_mod_cast hh
    exact_mod_cast (show (1:ℤ) ≤ symbol P (List.replicate (dim P) D) by omega)
  exact le_trans (le_mul_of_one_le_right (by positivity) h) (solid_standard hp hd)
def edgeCost (U : System) (P : Ideal R) (d : ℕ) :=
  mixed P (U::List.replicate d stageBox) / 88024^d
theorem edge_nn (hu : Good U) (hd : dim P = d+1) : 0 ≤ edgeCost U P d :=
  div_nonneg (mixed_nonneg ((ProperList.replicate (padded_good ..) _).cons hu) (by simp [hd]))
    (by positivity)
theorem graph_minimum (hp : P.IsPrime) (hd : dim P = d+1) (hs : Nonconstant P 3)
    (he : pEquation ∈ P) (hm : P ≤ stamp g w₀ z₀) :
    p7000*(14448/88024:ℚ)^d ≤ edgeCost T P d := by
  let F := shiftCoord 3 (point g w₀ z₀)
  let H := shiftCoord 4 (point g w₀ z₀)
  have hn : F ∉ P := hs _
  have hf : NZ P F := fun x h => (hp.mem_or_mem h).resolve_left hn
  have h₁ : P ⊔ Ideal.span {F} ≤ stamp g w₀ z₀ :=
    sup_le hm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
  have h₂ := stamp_prime g w₀ z₀
  obtain ⟨D₀,h₀,_⟩ := Ideal.exists_minimalPrimes_le h₁
  have h₃ : dim D₀+1 = dim P := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
  have h₄ : dim (P ⊔ Ideal.span {F}) = d :=
    le_antisymm (hf.cut_dim hd.le) (le_trans (by omega) (dim_anti h₀.le))
  have h₅ := solid_floor (show P ⊔ Ideal.span {F} ≠ ⊤ from fun e => h₂.ne_top (top_unique (e ▸ h₁))) h₄
  have hx : F^p7000-H ∈ P := by
    let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
    unfold F H shiftCoord
    rw [sub_pow_char,←map_pow,←(show point g w₀ z₀ 4 = point g w₀ z₀ 3^p7000 from seeds_eq g w₀ z₀),show ∀ a b c : R, a - b - (c-b) = a-c by intros;ring]
    exact he
  have hh : H ∈ T := by
    apply T.sub_mem
    · rw [T_varied];exact Submodule.subset_span (by simp)
    exact Submodule.one_le.mpr T_good.1 (Submodule.mem_one.mpr ⟨point g w₀ z₀ 4,rfl⟩)
  have hv := power_compare hf (ProperList.replicate (show Good stageBox from padded_good ..) d)
    (by simp [hd]) (show 0 < p7000 by decide) hx T_good hh
  refine (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg p7000)).trans ?_
  rw [area5,deg,h₄,←mul_div_assoc,edgeCost]
  exact div_le_div_of_nonneg_right hv (by positivity)
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasEdgeCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
theorem edge_low (hu : Good U) (hv : Good V) (h : stageBox = U*V^n) (hd : dim P = d+1) :
    ((n:ℚ)/88024) * edgeCost V P d ≤ area5 P (d+1) := by
  have hl := ProperList.replicate (show Good stageBox from padded_good ..) d
  have hv' : n*mixed P (V::List.replicate d stageBox) ≤ deg P stageBox := by
    rw [deg,hd,List.replicate_succ]
    conv_rhs => arg 2;lhs;rw [h]
    rw [mixed_plus hl (by simp [hd]) hu hv]
    exact le_add_of_nonneg_left (mixed_nonneg (hl.cons hu) (by simp [hd]))
  rw [edgeCost,area5,pow_succ]
  convert div_le_div_of_nonneg_right hv' (show (0:ℚ) ≤ 88024^d*88024 by positivity) using 1
  ring
theorem edge_t (hd : dim P = d+1) :
    Settlement.B * edgeCost T P d ≤ area5 P (d+1) := by
  have hh := edge_low (jet_good.mul (S_good.pow _)) T_good full_face hd
  push_cast at hh
  exact hh
theorem other_face : stageBox = «Y» * T^276800 * S^3120000 := by
  rw [full_face,mul_right_comm]
theorem edge_s (hd : dim P = d+1) :
    Settlement.A * edgeCost S P d ≤ area5 P (d+1) := by
  have hh := edge_low (jet_good.mul (T_good.pow _)) S_good other_face hd
  push_cast at hh
  exact hh
theorem edge_square (hp : P.IsPrime) (hd : dim P = 3) (hs : Nonconstant P 3) (hu : Good U) :
    mixed P [S,U,S] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hm := generic_dimension slotsS hp (independent_slotsS hp hs)
  rw [hd,Fintype.card_fin] at hm
  have hj : dim (P.map (generic slotsS Ω)) ≤ 2 := by omega
  have h₁ := hu.change_system (Generic 1) (generic slotsS Ω)
  have he := mixed_pow (l:=[liftSystem (Generic 1) (generic slotsS Ω) U])
    (by simpa [ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [mixed_perm (I:=P) ((repeat_pair hu S_good).cons S_good) hd.le ((List.Perm.swap S U []).cons S),
    mixed_slotsS hp hs (repeat_pair S_good hu) (by simp [hd]),List.map_cons,List.map_cons,
    List.map_nil,S_image,he]
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasEdgeTriple71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
theorem edge_expand (hp : P.IsPrime) (hd : dim P = 3) (hs : Nonconstant P 3)
    (hu : Good U) (n : ℕ) :
    mixed P [S,U*S^n,U*S^n] = mixed P [U,U,S] ∧
    3*n*mixed P [S,U*S^n,U*S^n] ≤ mixed P [U*S^n,U*S^n,U*S^n] := by
  have hh := hu.mul (S_good.pow n)
  have h₁ : mixed P [U,S,S] = 0 := (mixed_perm ((repeat_pair S_good S_good).cons hu) hd.le
    (List.Perm.swap S U [S])).trans (edge_square hp hd hs hu)
  have h₃ := mixed_nonneg (I:=P) ((repeat_pair hu hu).cons hu) hd.le
  rw [mixed_plus (J:=P) (repeat_pair hh hh) hd.le hu S_good,
    full_seed (J:=P) S_good hu S_good hd,full_seed (J:=P) hu hu S_good hd,h₁,
    edge_square hp hd hs S_good,edge_square hp hd hs hu]
  constructor
  · ring
  linarith only [h₃]
theorem edge_three (hp : P.IsPrime) (hd : dim P = 3) (hs : Nonconstant P 3) :
    3*Settlement.A * edgeCost S P 2 ≤ area5 P 3 ∧
    2*Settlement.B*degreeG P ≤ edgeCost S P 2 := by
  have hh := edge_expand hp hd hs (jet_good.mul (T_good.pow 276800)) 3120000
  rw [←other_face] at hh
  have hh' := hh.1
  have he := hh.2
  have hw : mixed P [«Y»*T^276800,«Y»*T^276800,S] = mixed P [S,«Y»*T^276800,«Y»*T^276800] :=
    mixed_perm ((repeat_pair (jet_good.mul (T_good.pow _)) S_good).cons
      (jet_good.mul (T_good.pow _))) hd.le
      (((List.Perm.swap S _ []).cons _).trans (List.Perm.swap S _ [_]))
  rw [hw,full_seed S_good jet_good T_good hd] at hh'
  have h₁ := mixed_nonneg (I:=P) ((repeat_pair jet_good S_good).cons jet_good) hd.le
  have h₂ := mixed_nonneg (I:=P) ((repeat_pair S_good T_good).cons T_good) hd.le
  rw [area5,deg,hd,edgeCost,degreeG,Settlement.A,Settlement.B]
  simp only [List.replicate_succ,List.replicate_zero]
  push_cast at hh' he
  constructor <;> linarith only [hh',he,h₁,h₂]
end Iris71.Certificate.Corridor.Section
end
end

set_option autoImplicit false
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R

open MvPolynomial (aeval)
open Iris71.Height
variable {v : K}

theorem stamp_le_of_coord (h : ∀ i, shiftCoord i (point g w₀ v) ∈ J) :
    stamp g w₀ v ≤ J := by
  have he : Ideal.Quotient.mkₐ Ω J =
      (Algebra.ofId Ω (R ⧸ J)).comp (aeval (R:=Ω) (point g w₀ v)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact Ideal.Quotient.eq.mpr (h i)
  intro F hF
  change aeval (R:=Ω) (point g w₀ v) F = 0 at hF
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [←Ideal.Quotient.mkₐ_eq_mk Ω,he,AlgHom.comp_apply,hF,map_zero]

theorem two_coords (hp : P.IsPrime) (hd : dim P = 2)
    (hz : P ≤ stamp g w₀ v) :
    ∃ i ≠ (2:Fin 5), shiftCoord i (point g w₀ v) ∉ P := by
  by_contra! h
  let F := shiftCoord 2 (point g w₀ v)
  have hm : stamp g w₀ v ≤ P ⊔ Ideal.span {F} := by
    apply stamp_le_of_coord
    intro i
    by_cases hi : i = 2
    · subst i
      exact (le_sup_right : Ideal.span {F} ≤ P ⊔ Ideal.span {F})
        (Ideal.subset_span (Set.mem_singleton _))
    exact (le_sup_left : P ≤ P ⊔ Ideal.span {F}) (h i hi)
  have hu : P ⊔ Ideal.span {F} ≤ stamp g w₀ v :=
    sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
  have hn : F ∉ P := by
    intro ha
    have h₀ := dim_anti (hm.trans (sup_le le_rfl
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))))
    rw [stamp_dim] at h₀
    omega
  have h₂ := stamp_prime g w₀ v
  obtain ⟨D₀,h₀,_⟩ := Ideal.exists_minimalPrimes_le hu
  have h₃ : dim D₀+1 = dim P :=
    MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
  have h₄ := dim_anti (hm.trans h₀.le)
  rw [stamp_dim] at h₄
  omega

theorem strong_axis (i : Fin 5) (hi : i ≠ 2) (y : Fin 5 → Ω) (r : ℕ) (hr : r ≤ 28896) :
    shiftCoord i y ^ r ∈ stageBox := by
  have hh : (varied Ω (MvPolynomial.X i : R)) ^ r ≤ stageBox := by
    apply varied_le
    intro n hn
    rw [stageBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff,
      MvPolynomial.support_X_pow]
    intro m hm
    simp only [Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    let u := Finsupp.single i n
    change u 0 + u 1 + u 2 ≤ 88024 ∧ u 1 + 2*u 2 ≤ 28896 ∧ _
    have h₀ (j : Fin 5) : u j ≤ n := by
      rw [show u = Finsupp.single i n from rfl,Finsupp.single_apply]
      split <;> omega
    have hz : u 2 = 0 := Finsupp.single_eq_of_ne hi.symm
    refine ⟨by have := h₀ 0; have := h₀ 1; omega,by have := h₀ 1; omega,?_⟩
    intro k
    fin_cases k
    · change u 3 ≤ 3120000; exact (h₀ _).trans (by omega)
    change u 4 ≤ 276800; exact (h₀ _).trans (by omega)
  refine hh (Submodule.pow_mem_pow _ ?_ r)
  refine Submodule.sub_mem _ (varied_var _) ?_
  exact Submodule.one_le.mpr (varied_good _).1 (Submodule.mem_one.mpr ⟨y i,rfl⟩)

theorem marked_surface (hp : P.IsPrime) (hd : dim P = 2) (hz : P ≤ stamp g w₀ v) :
    (28896*14448:ℚ) ≤ mixed P (List.replicate 2 stageBox) := by
  obtain ⟨i,hi,hn⟩ := two_coords hp hd hz
  let F := shiftCoord i (point g w₀ v)
  have hf : NZ P F := fun x h => (hp.mem_or_mem h).resolve_left hn
  have h₁ : P ⊔ Ideal.span {F} ≤ stamp g w₀ v :=
    sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
  have h₂ := stamp_prime g w₀ v
  obtain ⟨D₀,h₀,_⟩ := Ideal.exists_minimalPrimes_le h₁
  have h₃ : dim D₀+1 = dim P :=
    MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
  have h₄ : dim (P ⊔ Ideal.span {F}) = 1 :=
    le_antisymm (hf.cut_dim hd.le) (le_trans (by omega) (dim_anti h₀.le))
  have h₅ := solid_floor (show P ⊔ Ideal.span {F} ≠ ⊤ from fun e => h₂.ne_top (top_unique (e ▸ h₁))) h₄
  have hx (r : ℕ) (hr : 0 < r) (hr' : r ≤ 28896) :=
    power_compare hf (ProperList.replicate (show Good stageBox from padded_good ..) 1)
      (by simp [hd]) hr (show F^r-F^r ∈ P from by rw [sub_self];exact zero_mem _)
      (show Good stageBox from padded_good ..) (strong_axis i hi (point g w₀ v) r hr')
  have hv := hx 28896 (by decide) le_rfl
  rw [area5,deg,h₄] at h₅
  norm_num [List.replicate_succ] at hv h₅ ⊢
  linarith only [hv,h₅]
end Iris71.Certificate.Corridor.Section
end
end
/- AtlasSeedSingle71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasSeedCount71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
theorem edge_charge (hp : P.IsPrime) (hd : dim P = d+1) (hi : seedIdeal P ≠ ⊥)
    (hf : pEquation ∉ P) (hz : On g w₀ P Γ) :
    (14448/88024:ℚ)^d * Γ.card ≤ p7000*edgeCost S P d + edgeCost T P d := by
  obtain ⟨D₀,hq⟩ := proper_cut hp hf hd
  have hh := div_sum hq hp hd hf hz (fun z _ => pEquation_zero g w₀ z)
    (show (0:ℚ) ≤ 14448^d by positivity) (price:=fun J => mixed J (List.replicate d stageBox))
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
  have hl := ProperList.replicate (show Good stageBox from padded_good ..) d
  have hk (n : ℕ) {D : List (Ideal R)}
      (q : Divisor P (MvPolynomial.X 3 ^ n - MvPolynomial.X 4) d D) :
      (D.map (fun J => mixed J (List.replicate d stageBox))).sum ≤
      n*mixed P (S::List.replicate d stageBox) + mixed P (T::List.replicate d stageBox) := by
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
    (show (0:ℚ) ≤ 28896*14448 by positivity) (price:=fun J => mixed J (List.replicate 2 stageBox))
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
  have hl := ProperList.replicate (show Good stageBox from padded_good ..) 2
  have hk (n : ℕ) {D : List (Ideal R)}
      (q : Divisor P (MvPolynomial.X 3 ^ n - MvPolynomial.X 4) 2 D) :
      (D.map (fun J => mixed J (List.replicate 2 stageBox))).sum ≤
      n*mixed P (S::List.replicate 2 stageBox) + mixed P (T::List.replicate 2 stageBox) := by
    have he := q.globals _ _ hl (by simp) ((S_good.pow n).mul T_good) (graph_member n)
    rw [mixed_mul hl (by simp [hd]) (S_good.pow n) T_good,mixed_pow hl (by simp [hd]) S_good] at he
    exact he
  rw [edgeCost,edgeCost,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (hh.trans (hk p7000 hq)) (by positivity)
end Iris71.Certificate.Corridor.Section
end
end
