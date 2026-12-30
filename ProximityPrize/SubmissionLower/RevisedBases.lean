import ProximityPrize.SubmissionLower.RevisedSky083
import ProximityPrize.SubmissionLower.RevisedScreen
import ProximityPrize.SubmissionLower.Frost092
import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.PeakWindow7114
import ProximityPrize.SubmissionLower.QuinticWind6820
import ProximityPrize.SubmissionLower.RevisedSale
import ProximityPrize.SubmissionLower.LinesPhysical7112

set_option linter.all false
set_option Elab.async false

section UnitRevisedBases
set_option autoImplicit false
/- AtlasCylinder71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
open Atlas71.Multi Koala73.Geometry Algebra
variable {I : Ideal (MvPolynomial (Fin n) k)}
variable {U : Submodule k (MvPolynomial (Fin n) k)}
abbrev incl (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n+1)) k := rename Fin.castSucc
def axes (I : Ideal B) : A →ₐ[k] Polynomial (B ⧸ I) :=
  (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ k I)).comp (roll k n).toAlgHom
def cyl (I : Ideal B) := RingHom.ker (axes I)
def base (P : Ideal A) := P.comap (incl k n)
theorem axes_eq (f : A) : axes I f = Polynomial.map (Ideal.Quotient.mk I) (roll k n f) := rfl
theorem cylinder_prime (hp : I.IsPrime) : (cyl I).IsPrime := RingHom.ker_isPrime _
theorem cylinder_mem (f : A) : f ∈ cyl I ↔ ∀ i, (roll k n f).coeff i ∈ I := by
  rw [cyl,RingHom.mem_ker,axes_eq,Polynomial.ext_iff]
  simp only [Polynomial.coeff_zero,Polynomial.coeff_map,Ideal.Quotient.eq_zero_iff_mem]
theorem cylinder_dim (hp : I.IsPrime) : dim (cyl I) = dim I + 1 := by
  have hs : Function.Surjective (axes I) := (Polynomial.map_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective).comp (roll k n).surjective
  have he := AlgEquiv.trdeg_eq (R:=k) («A»:=A ⧸ cyl I) (A':=Polynomial (B ⧸ I))
    (Ideal.quotientKerAlgEquivOfSurjective (f:=axes I) hs)
  rw [←trdeg_add_eq k (B ⧸ I) («A»:=Polynomial (B ⧸ I)),Polynomial.trdeg_of_isDomain,quotient_dimension hp,
    quotient_dimension (cylinder_prime hp)] at he
  exact_mod_cast he
theorem roll_X : roll k n (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
  rw [roll_eq,rename_X,finRotate_last,finSuccEquiv_X_zero]
theorem cyl_le (P : Ideal A) : cyl (base P) ≤ P := by
  intro f hf
  have hh := (cylinder_mem f).mp hf
  have he : f = ∑ i ∈ (roll k n f).support,
      incl k n ((roll k n f).coeff i) * MvPolynomial.X (Fin.last n)^i := by
    apply (roll k n).injective
    rw [map_sum]
    simp only [map_mul, map_pow, roll_X, incl, roll_rename]
    exact Polynomial.as_sum_support_C_mul_X_pow _
  rw [he]
  exact P.sum_mem (fun i _ => Ideal.mul_mem_right _ _ (hh i))
theorem base_step (hp : P.IsPrime) : dim P ≤ dim (base P) + 1 :=
  (dim_anti (cyl_le P)).trans_eq (cylinder_dim (hp.comap (incl k n)))
theorem cylinder_of_dim (hp : P.IsPrime) (hd : dim (base P) < dim P) : cyl (base P) = P :=
  prime_eq_of_dim (cylinder_prime (hp.comap _)) hp.ne_top (cyl_le P)
    (by rw [cylinder_dim (I:=base P) (hp.comap (incl k n))];exact hd)
end Atlas71.Last
end
end

/- AtlasCylinderCut71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
open Atlas71.Multi Koala73.Geometry Algebra
variable {I : Ideal (MvPolynomial (Fin n) k)}
variable {U : Submodule k (MvPolynomial (Fin n) k)}
local notation "tₓ" => (MvPolynomial.X (Fin.last n) : A)
theorem axes_surj (I : Ideal B) : Function.Surjective (axes I) :=
  (Polynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).comp
    (roll k n).surjective
theorem axes_t (I : Ideal B) : axes I tₓ = Polynomial.X := by
  rw [axes_eq,roll_X,Polynomial.map_X]
theorem axes_incl (I : Ideal B) (f : B) :
    axes I (incl k n f) = Polynomial.C (Ideal.Quotient.mk I f) := by
  rw [axes_eq,incl,roll_rename,Polynomial.map_C]
theorem cyl_comap (I : Ideal B) : base (cyl I) = I := by
  ext f
  rw [base,Ideal.mem_comap,cyl,RingHom.mem_ker,axes_incl,Polynomial.C_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem]
def atZero (I : Ideal B) : A →ₐ[k] B ⧸ I :=
  ((Polynomial.aeval 0).restrictScalars k).comp (axes I)
theorem atZero_eq (I : Ideal B) (f : A) :
    atZero I f = Polynomial.eval 0 (axes I f) := rfl
theorem atZero_comap (I : Ideal B) : base (RingHom.ker (atZero I)) = I := by
  ext f
  rw [base,Ideal.mem_comap,RingHom.mem_ker,atZero_eq,axes_incl,
    Polynomial.eval_C,Ideal.Quotient.eq_zero_iff_mem]
theorem atZero_cut (I : Ideal B) : cyl I ⊔ Ideal.span {tₓ} = RingHom.ker (atZero I) := by
  apply le_antisymm
  · apply sup_le
    · intro f hf
      have hh : axes I f = 0 := hf
      rw [RingHom.mem_ker,atZero_eq,hh,Polynomial.eval_zero]
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,atZero_eq,axes_t,Polynomial.eval_X]
  intro f hf
  rw [RingHom.mem_ker,atZero_eq,←Polynomial.coeff_zero_eq_eval_zero] at hf
  obtain ⟨g,hg⟩ := Polynomial.X_dvd_iff.mpr hf
  obtain ⟨u,rfl⟩ := axes_surj I g
  have he : f - tₓ * u ∈ cyl I := by
    rw [cyl,RingHom.mem_ker,map_sub,map_mul,axes_t,hg,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,he,_,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),sub_add_cancel _ _⟩
theorem atZero_dim (hp : I.IsPrime) : dim (RingHom.ker (atZero I)) = dim I := by
  have hs : Function.Surjective (atZero I) := by
    intro z
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨incl k n y,by rw [atZero_eq,axes_incl,Polynomial.eval_C]⟩
  have he := AlgEquiv.trdeg_eq (R:=k) («A»:=A ⧸ RingHom.ker (atZero I)) (A':=B ⧸ I)
    (Ideal.quotientKerAlgEquivOfSurjective hs)
  rw [quotient_dimension (RingHom.ker_isPrime _),quotient_dimension hp] at he
  exact_mod_cast he
end Atlas71.Last
end
end

/- AtlasCylinderSize71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
open Atlas71.Multi Koala73.Geometry Algebra
variable {I : Ideal (MvPolynomial (Fin n) k)}
variable {U : Submodule k (MvPolynomial (Fin n) k)}
local notation "tₓ" => (MvPolynomial.X (Fin.last n) : A)
variable [Infinite k]
variable {l : List (Submodule k (MvPolynomial (Fin n) k))}
def ray (k : Type) [Field k] (n : ℕ) := varied k (MvPolynomial.X (Fin.last n) :
  MvPolynomial (Fin (n+1)) k)
theorem cylinder_cut (hp : I.IsPrime) (hl : ProperList l) (hd : dim I ≤ l.length) :
    mixed I l ≤ mixed (cyl I) (ray k n :: l.map (carry (incl k n))) := by
  have ht : tₓ ∉ cyl I := by
    rw [cyl,RingHom.mem_ker,axes_t]
    exact Polynomial.X_ne_zero
  have hh : NZ (cyl I) tₓ := fun _ h => ((cylinder_prime hp).mem_or_mem h).resolve_left ht
  have h₀ : ProperList (l.map (carry (incl k n))) := by
    intro B₀ h
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp h
    exact carry_good _ (hl _ hV)
  have hx := hh.mixed_cut h₀ (by rw [cylinder_dim hp,List.length_map];omega)
    (varied_good tₓ) (Submodule.subset_span (by simp))
  rw [atZero_cut] at hx
  apply le_trans _ hx
  obtain ⟨a,ha,he⟩ := projection_degree (RingHom.ker_isPrime (atZero I)) (incl k n)
    ((atZero_dim hp).trans (congrArg dim (atZero_comap I).symm))
  have hv := he l hl ((congrArg dim (atZero_comap I)).le.trans hd)
  change _ = _ * mixed (base (RingHom.ker (atZero I))) l at hv
  rw [atZero_comap] at hv
  rw [hv]
  exact le_mul_of_one_le_left (mixed_nonneg hl hd) (by exact_mod_cast (show 1 ≤ a from ha))
theorem cylinder_bound (hp : P.IsPrime) (he : dim P = dim (base P)+1)
    (hl : ProperList l) (hd : dim (base P) ≤ l.length) :
    mixed (base P) l ≤ mixed P (ray k n :: l.map (carry (incl k n))) := by
  have h := cylinder_cut (I:=base P) (hp.comap _) hl hd
  rwa [cylinder_of_dim hp (by omega)] at h
end Atlas71.Last
end
end

/- AtlasExtraSeed71 -/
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
abbrev Ring4 := MvPolynomial (Fin 4) Ω
def retainVar (i : Fin 5) : Fin 4 → Fin 5 := ![0,1,2,i]
def projectVar (i : Fin 5) : Ring4 →ₐ[Ω] R := rename (retainVar i)
def removeOne (i : Fin 5) (P : Ideal R) := P.comap (projectVar i)
def segment (i : Fin 5) := varied Ω (MvPolynomial.X i : R)
theorem projectVar_cast (i : Fin 5) :
    (projectVar i).comp (incl Ω 3) = fromJet := by
  ext j : 1
  simp only [projectVar,incl,fromJet,AlgHom.comp_apply,MvPolynomial.rename_X]
  fin_cases j <;> rfl
theorem projectVar_s : projectVar 3 = incl Ω 4 := by
  have he : retainVar 3 = Fin.castSucc := by funext i;fin_cases i <;> rfl
  rw [projectVar,he]
theorem first_base (P : Ideal R) : removeOne 3 P = base (n:=4) P := by
  rw [removeOne,projectVar_s];rfl
theorem extra_base (P : Ideal R) (i : Fin 5) : base (n:=3) (removeOne i P) = jetIdeal P := by
  ext f
  change (projectVar i).comp (incl Ω 3) f ∈ P ↔ fromJet f ∈ P
  rw [projectVar_cast]
theorem roll_project (f : Ring4) :
    roll Ω 4 (projectVar 4 f) = Polynomial.map (incl Ω 3).toRingHom (roll Ω 3 f) := by
  let h := (roll Ω 4).toAlgHom.comp (projectVar 4)
  let h' := (Polynomial.mapAlgHom (incl Ω 3)).comp (roll Ω 3).toAlgHom
  have he : h = h' := by
    ext i : 1
    change roll Ω 4 (projectVar 4 (MvPolynomial.X i)) =
      Polynomial.map (incl Ω 3).toRingHom (roll Ω 3 (MvPolynomial.X i))
    induction i using Fin.lastCases with
    | last =>
      rw [projectVar,MvPolynomial.rename_X,roll_X,Polynomial.map_X]
      exact roll_X (n:=4)
    | cast i =>
      rw [projectVar,MvPolynomial.rename_X]
      have hh : retainVar 4 i.castSucc = i.castSucc.castSucc := by fin_cases i <;> rfl
      rw [hh,←MvPolynomial.rename_X,roll_rename,←MvPolynomial.rename_X,roll_rename,Polynomial.map_C]
      rfl
  exact AlgHom.congr_fun he f
theorem extra_t (hp : P.IsPrime) (hd : dim (removeOne 3 P) < dim P) :
    removeOne 4 P = cyl (n:=3) (jetIdeal P) := by
  rw [first_base] at hd
  have hc := cylinder_of_dim (n:=4) hp hd
  ext f
  rw [removeOne,Ideal.mem_comap,cylinder_mem]
  conv_lhs => rw [←hc]
  rw [cylinder_mem,roll_project]
  simp only [Polynomial.coeff_map,←extra_base P 3,first_base]
  rfl
theorem jet_steps (hp : P.IsPrime) (i : Fin 5) :
    dim (jetIdeal P) ≤ dim (removeOne i P) ∧ dim (removeOne i P) ≤ dim (jetIdeal P)+1 := by
  have h : (removeOne i P).IsPrime := hp.comap _
  rw [← extra_base P i]
  exact ⟨dim_pullback _ h,base_step h⟩
theorem select_seed (hp : P.IsPrime) (hd : dim (jetIdeal P) < dim P) :
    dim (removeOne 3 P) = dim (jetIdeal P)+1 ∨ dim (removeOne 4 P) = dim (jetIdeal P)+1 := by
  by_cases he : dim (removeOne 3 P) < dim P
  · right;rw [extra_t hp he,cylinder_dim (I:=jetIdeal P) (hp.comap _)]
  exact Or.inl (le_antisymm (jet_steps hp 3).2 (by omega))
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasExtraPower71 -/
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
theorem carry_ray (i : Fin 5) :
    carry (projectVar i) (ray Ω 3) = segment i := by
  simp [carry,projectVar,ray,varied,segment,Submodule.map_span]
  rfl
theorem carry_jet (i : Fin 5) :
    carry (projectVar i) (carry (incl Ω 3) jetBox) = «Y» := by
  have h : carry ((projectVar i).comp (incl Ω 3)) jetBox = «Y» := by
    rw [projectVar_cast];exact jet_box_eq
  rw [carry,carry,←Submodule.map_comp]
  exact h
theorem independent_seed (hp : P.IsPrime) (h : ¬OneLight P) (hs : i₀ = 3 ∨ i₀ = 4) :
    ∃ j, PowersFree (projectVar i₀) P p7000 j := by
  let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
  rcases hs with rfl | rfl
  · exact ⟨4,derivation_free hp (pderiv 4) (by rw [pderiv_X_self];exact hp.one_notMem)
      (kills_rename (f:=retainVar 3) _ (fun i => pderiv_X_of_ne (by fin_cases i <;> decide)))
      (fun _ hf => (one_free h hf).2) le_rfl⟩
  exact ⟨3,derivation_free hp (pderiv 3) (by rw [pderiv_X_self];exact hp.one_notMem)
      (kills_rename (f:=retainVar 4) _ (fun i => pderiv_X_of_ne (by fin_cases i <;> decide)))
      (fun _ hf => (one_free h hf).1) le_rfl⟩
theorem seed_deg (hp : P.IsPrime) (he : dim P = dim (jetIdeal P)+1)
    (hd : dim P = dim (removeOne i₀ P)) (hs : i₀ = 3 ∨ i₀ = 4)
    (hn : n = 1 ∨ (n = p7000 ∧ ¬ OneLight P)) :
    (n:ℚ)*deg (jetIdeal P) jetBox ≤ mixed P (segment i₀::List.replicate (dim (jetIdeal P)) «Y») := by
  have ha : ∃ a : ℕ, n ≤ a ∧ ∀ l : List (Submodule Ω Ring4), ProperList l →
      dim (removeOne i₀ P) ≤ l.length →
      mixed P (l.map (carry (projectVar i₀))) = (a:ℚ)*mixed (removeOne i₀ P) l := by
    rcases hn with rfl | ⟨rfl,hn⟩
    · exact projection_degree hp (projectVar i₀) hd
    obtain ⟨j,hj⟩ := independent_seed hp hn hs
    exact projection_floor hp _ hd hj
  obtain ⟨a,ha,hm⟩ := ha
  have hp' : (removeOne i₀ P).IsPrime := hp.comap _
  have hc := cylinder_bound (n:=3) hp' (by rw [extra_base,←hd,he])
    (ProperList.replicate jet_box_good (dim (jetIdeal P))) (by rw [extra_base,List.length_replicate])
  rw [extra_base,List.map_replicate] at hc
  have hm' := hm _ ((ProperList.replicate (carry_good (incl Ω 3) jet_box_good)
    (dim (jetIdeal P))).cons (varied_good (MvPolynomial.X (Fin.last 3) : Ring4))) (by
      rw [List.length_cons,List.length_replicate,←hd,he])
  change mixed P ((ray Ω 3::List.replicate (dim (jetIdeal P))
    (carry (incl Ω 3) jetBox)).map (carry (projectVar i₀))) = _ at hm'
  rw [List.map_cons,List.map_replicate,carry_jet,carry_ray] at hm'
  rw [hm']
  exact mul_le_mul (Nat.cast_le.mpr ha) hc (deg_nonneg jet_box_good _) (by positivity)
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasExtraFloor71 -/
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
theorem jet_simplex (hk : k ≤ 14448) : standard (Fin 3) Ω ^ k ≤ jetBox := by
  rw [standard_pow]
  intro f hf
  rw [MvPolynomial.mem_restrictTotalDegree,MvPolynomial.totalDegree] at hf
  rw [jetBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hh := (Finset.sup_le_iff.mp hf) m hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_three] at hh
  change m 0 + m 1 + m 2 ≤ 88024 ∧ m 1 + 2*m 2 ≤ 28896 ∧ _
  exact ⟨by omega,by omega,fun i => Fin.elim0 i⟩
theorem jetSimplex_power {J : Ideal JetRing} (h : standard (Fin 3) Ω ^ k ≤ jetBox) :
    (k:ℚ)^dim J * deg J (standard (Fin 3) Ω) ≤ deg J jetBox := by
  rw [←deg_pow (standard_good ..)]
  exact deg_mono _ ((standard_good ..).pow k) jet_box_good h
theorem jetMass_floor (hp : P.IsPrime) :
    (14448/88024:ℚ)^dim (jetIdeal P) ≤ jetMass P := by
  let D := standard (Fin 3) Ω
  have hh : 0 < deg (jetIdeal P) D := deg_positive
    (show (jetIdeal P).IsPrime from hp.comap _).ne_top (standard_good ..) (standard_ample _ _)
  have h : 1 ≤ deg (jetIdeal P) D := by
    unfold deg mixed at hh ⊢
    have hcast : (0:ℤ) < symbol (jetIdeal P) (List.replicate (dim (jetIdeal P)) D) := by exact_mod_cast hh
    exact_mod_cast (show (1:ℤ) ≤ symbol (jetIdeal P) (List.replicate (dim (jetIdeal P)) D) by omega)
  have he := jetSimplex_power (J:=jetIdeal P) (k:=14448) (jet_simplex le_rfl)
  rw [jetMass,div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast at he
  exact (le_mul_of_one_le_right (by positivity) h).trans he
theorem segment_wide (hk : k ≤ 276800) (hs : i₀ = 3 ∨ i₀ = 4) : segment i₀ ^ k ≤ stageBox := by
  have hb (f : R) (a : Fin 2 → ℕ) (ha : ∀ i, a i ≤ Atlas71.Physical.Revised.limits i+1)
      (hf : f ∈ boxSpace slots Ω 0 0 a) : f ∈ stageBox := by
    obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
    apply (box_mem slots).mpr
    exact ⟨h₁.trans (by decide),h₂.trans (by decide),fun i => (h₃ i).trans (ha i)⟩
  rcases hs with rfl | rfl
  · rw [segment,← S_varied,S,seeds_pow]
    exact fun f hf => hb f _ (by intro i;fin_cases i <;> simp [Atlas71.Physical.Revised.limits];omega) hf
  rw [segment,← T_varied,T,seeds_pow]
  exact fun f hf => hb f _ (by intro i;fin_cases i <;> simp [Atlas71.Physical.Revised.limits];omega) hf
theorem segment_mass_aux (hk : k ≤ 276800) (hs : i₀ = 3 ∨ i₀ = 4) (hd : dim P = d+1) :
    (k:ℚ)*mixed P (segment i₀::List.replicate d «Y») ≤ deg P stageBox := by
  have h₁ := ProperList.replicate jet_good d
  have h₂ : Good (segment i₀) := varied_good _
  have h₃ : Good stageBox := padded_good ..
  have hv := mixed_mono (I:=P) h₁ (by simp [hd]) (h₂.pow k) h₃ (segment_wide hk hs)
  rw [mixed_pow h₁ (by simp [hd]) h₂] at hv
  rw [deg,hd,List.replicate_succ]
  refine le_trans hv ?_
  have h₄ : ProperList [stageBox] := by simpa [ProperList] using h₃
  have hh := replicate_mono (I:=P) (n:=d) h₄ (by simp [hd]) jet_good h₃ jet_wide
  rw [mixed_perm (h₁.cons h₃) (by simp [hd]) (List.perm_append_singleton _ _).symm,
      mixed_perm ((ProperList.replicate h₃ d).cons h₃) (by simp [hd]) (List.perm_append_singleton _ _).symm]
  exact hh
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasExtraLight71 -/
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
theorem seed_price (hp : P.IsPrime) (he : dim P = dim (jetIdeal P)+1)
    (hn : n = 1 ∨ (n = p7000 ∧ ¬ OneLight P)) :
    Settlement.B*(n:ℚ)*jetMass P ≤ area5 P (dim P) := by
  have ha (i : Fin 5) (hs : i = 3 ∨ i = 4) (hd : dim (removeOne i P) = dim (jetIdeal P)+1) :
      Settlement.B*(n:ℚ)*jetMass P ≤ area5 P (dim P) := by
    have hh := (mul_le_mul_of_nonneg_left (seed_deg hp he (he.trans hd.symm) hs hn)
      (show (0:ℚ) ≤ (276800:ℕ) by norm_num)).trans (segment_mass_aux (by decide : 276800 ≤ 276800) hs he)
    push_cast at hh
    unfold Settlement.B jetMass area5
    rw [he,pow_succ]
    apply (le_div_iff₀ (by positivity)).mpr
    convert hh using 1
    field_simp
  rcases select_seed hp (by omega) with h|h
  · exact ha 3 (.inl rfl) h
  exact ha 4 (.inr rfl) h
/-- In dimension three there are two copies of the chosen segment in
the linear part of the expansion with one fixed jet factor. -/
private theorem twice_segment_aux (hu : Good U) (hv : Good V) (hd : dim P = 3)
    (e : stageBox = «Y» * U^k * V^n) (hn : 276800 ≤ n) :
    (553600:ℚ) * mixed P [V,«Y»,«Y»] ≤ deg P stageBox := by
  have hw : Good stageBox := padded_good ..
  have h₀ := mixed_mono (I:=P) (repeat_pair hw hw) hd.le jet_good hw jet_wide
  rw [deg,hd]
  refine le_trans ?_ h₀
  rw [e,full_seed jet_good (jet_good.mul (hu.pow k)) hv hd]
  have h₁ := mixed_nonneg (I:=P)
    ((repeat_pair (jet_good.mul (hu.pow k)) jet_good).cons (jet_good.mul (hu.pow k))) hd.le
  have h₂ := mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons hv) hd.le
  have h₃ := mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons hu) hd.le
  have h₄ := mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons jet_good) hd.le
  have h₅ : (553600:ℚ) ≤ 2*(n:ℚ) := by exact_mod_cast (show 553600 ≤ 2*n by omega)
  have he := mixed_perm (I:=P) ((repeat_pair jet_good jet_good).cons hv) hd.le
    ((List.Perm.swap «Y» V [«Y»]).trans ((List.Perm.swap «Y» V []).cons «Y»))
  rw [he,mixed_plus (repeat_pair jet_good hv) hd.le jet_good hu]
  linarith only [h₁,mul_nonneg (sq_nonneg (n:ℚ)) h₂,
    mul_nonneg (show 0 ≤ 2*(n:ℚ) by positivity) (mul_nonneg (Nat.cast_nonneg k) h₃),
    mul_le_mul_of_nonneg_right h₅ h₄]
private theorem twice_segment (hs : i₀ = 3 ∨ i₀ = 4) (hd : dim P = 3) :
    (553600:ℚ) * mixed P [segment i₀,«Y»,«Y»] ≤ deg P stageBox := by
  rcases hs with rfl | rfl
  · rw [segment,← S_varied]
    exact twice_segment_aux T_good S_good hd
      (show stageBox = «Y» * T^276800 * S^3120000 by rw [full_face,mul_right_comm]) (by decide)
  rw [segment,← T_varied]
  exact twice_segment_aux S_good T_good hd full_face (by decide)
theorem double_seed_price (hp : P.IsPrime) (hd : dim P = 3) (hj : dim (jetIdeal P) = 2)
    (hn : ¬ OneLight P) :
    2*Settlement.B*(p7000:ℚ)*jetMass P ≤ area5 P 3 := by
  have he : dim P = dim (jetIdeal P)+1 := by omega
  have ha (i : Fin 5) (hs : i = 3 ∨ i = 4) (h : dim (removeOne i P) = dim (jetIdeal P)+1) :
      2*Settlement.B*(p7000:ℚ)*jetMass P ≤ area5 P 3 := by
    have hs' := seed_deg hp he (he.trans h.symm) hs (.inr ⟨rfl,hn⟩)
    rw [hj] at hs'
    have h₁ := (mul_le_mul_of_nonneg_left hs' (show (0:ℚ) ≤ 553600 by norm_num)).trans
      (twice_segment hs hd)
    rw [Settlement.B,jetMass,area5,hj]
    apply (le_div_iff₀ (by norm_num)).mpr
    convert h₁ using 1
    ring
  rcases select_seed hp (by omega) with h|h
  · exact ha 3 (.inl rfl) h
  exact ha 4 (.inr rfl) h
theorem jet_dimension (hp : P.IsPrime) :
    dim (jetIdeal P) ≤ dim P ∧ dim P ≤ dim (jetIdeal P)+2 := by
  have hh := base_step (n:=4) hp
  rw [←first_base] at hh
  exact ⟨dim_pullback _ hp,by have := (jet_steps hp 3).2;omega⟩
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedBases

section UnitRevisedEdges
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
end UnitRevisedEdges

section UnitRevisedTrace
set_option autoImplicit false
/- AtlasTrace71 -/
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
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTracePrice71 -/
section
set_option maxHeartbeats 4000000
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
    (hs : Γ' ⊆ Γ) (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5516) (hΓ : Γ ⊆ Δ)
    (hF : Bound Q₁ d w₁ (seedCap a₁))
    (hz : ∀ z ∈ Γ', eval (physicalPoint g w₀ z) Q₁ = 0)
    (hv : ∀ z ∈ Γ', eval (physicalPoint g w₀ z) (pderiv 2 Q₁) ≠ 0) :
    (Γ'.card:ℚ) ≤ 263460*q := by
  have hx : ∀ z ∈ Γ', aeval (point g w₀ z) (includeRaw Q₁) = 0 :=
    fun z h => by rw [raw_eval,hz z h,map_zero]
  have hr : ∀ z ∈ Γ', eval (point g w₀ z) (includeRaw (implicitMotor Q₁).B) ≠ 0 := by
    intro z h
    apply (implicit_sep _).mpr
    rw [includeRaw,MvPolynomial.pderiv_map]
    change aeval (point g w₀ z) (includeRaw (pderiv 2 Q₁)) ≠ 0
    rw [raw_eval,ne_eq,map_eq_zero_iff _ (algebraMap BaseField Ω).injective]
    exact hv z h
  have hc := implicit_reads72 hx hr
  have hd' := implicit_speed hF hw hd
  obtain ⟨A₀,hA,he⟩ := tr.doubled hd'.tile_B
  choose G₀ hg he' using fun i => tr.doubled (hd'.tile_G i)
  have hu : Ruling.Tuned.Coverage tr.J tr.e (2*d) (2*w₁) (fun i => 2*tr.b i) :=
    Ruling.Tuned.Coverage.of_coordinates hd'.positive (hd'.positive.trans hd'.range)
      (fun i => .inl (Nat.mul_pos (by decide) (tr.pos i)))
  have h₁ : (Γ'.card:ℚ) ≤ 65865^1 * mixed tr.J (List.replicate 1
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
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceGrant71 -/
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
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceSeed71 -/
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
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceTurn71 -/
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
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceMotion71 -/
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
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5516) (hΓ : Γ ⊆ Δ)
    (hd : 2*m+2 ≤ d) (hl : d < p7000) (hq : 0 ≤ q)
    (hn : q+1 < grantSize d m a₁) (hc : a₁ < Γ.card) :
    (Γ.card:ℚ) ≤ 263461*q := by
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
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceJet71 -/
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
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
theorem jet_trace (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim (jetIdeal P) = 1) (hz : On g w₀ P Γ) :
    Nonempty (Trace g w₀ Γ 0 11003 3612 0 (11003*jetMass P)) := by
  refine ⟨threeSlots,(fun _ => 0),fun i => Fin.elim0 i,jetIdeal P,hp.comap _,hd,
    jets g w₀,Ruling.Tuned.jets_inj pk hs,?_,?_,?_⟩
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
theorem jet_count (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5516) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim (jetIdeal P) = 1) (hz : On g w₀ P Γ) (hc : jetMass P ≤ 2600000) :
    (Γ.card:ℚ) ≤ 2898861383 * jetMass P := by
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
theorem jet_trace_four (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim (jetIdeal P) = 1) (hz : On g w₀ P Γ) :
    Nonempty (Trace g w₀ Γ 0 22006 7224 0 (22006*jetMass P)) := by
  refine ⟨threeSlots,(fun _ => 0),fun i => Fin.elim0 i,jetIdeal P,hp.comap _,hd,
    jets g w₀,Ruling.Tuned.jets_inj pk hs,?_,?_,?_⟩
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
theorem jet_count_four (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5516) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim (jetIdeal P) = 1) (hz : On g w₀ P Γ) (hc : jetMass P ≤ 3160590) :
    (Γ.card:ℚ) ≤ 5797722766 * jetMass P := by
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
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedTrace

section UnitRevisedBroad
set_option autoImplicit false
/- AtlasTraceFour71 -/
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
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceCounts71 -/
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
  have hv : Good stageBox := padded_good ..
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
theorem larger_room {d m a₁ n r : ℕ} (hd : 2*m+2 ≤ d)
    (h₀ : n*d ≤ 88024) (h₁ : n*(2*m+2) ≤ 28896) (h₂ : n*a₁ ≤ 3120000+r) :
    carry (incl Ω 4) ((boxSpace fourSlots Ω d (2*m+2) (fun _ => a₁))^n) ≤ stageBox * S^r := by
  rw [full_face,mul_right_comm _ (T^276800),mul_assoc «Y»,←pow_add,←seedBox]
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
    {U : Submodule Ω Ring4} (hu' : Good U) {u r : ℕ} (hr : carry (incl Ω 4) (U^u) ≤ stageBox * S^r)
    (hn : 0 < u) {q : ℚ} (hy : 88024 * edgeCost T P 1 +
      (r:ℚ) * (88024/276800) * edgeCost S P 1 ≤ (u:ℚ) * q) :
    mixed (base P) [U] ≤ q := by
  have hl : ProperList [U^u] := by
    simpa [ProperList] using hu'.pow u
  have hh := cylinder_bound (n:=4) hp (by rw [hb,hd]) hl (by simp [hb])
  rw [List.map_cons,List.map_nil,mixed_pow (l:=[]) (by simp [ProperList]) hb.le hu',
    show ray Ω 4 = T from T_varied.symm] at hh
  have hv := carry_good (incl Ω 4) (hu'.pow u)
  have hu : Good stageBox := padded_good ..
  have step (r : ℕ) (h : carry (incl Ω 4) (U^u) ≤ stageBox*S^r) :
      mixed P [T,carry (incl Ω 4) (U^u)] ≤ mixed P [T,stageBox] + r * mixed P [S,T] := by
    have h₁ := mixed_mono (I:=P) (l:=[T]) (by simpa [ProperList] using T_good)
      hd.le hv (hu.mul (S_good.pow r)) h
    rw [mixed_perm (repeat_pair hv T_good) hd.le (List.Perm.swap ..),
        mixed_plus (J:=P) (L:=[T]) (by simpa [ProperList] using T_good) hd.le hu S_good r,
        mixed_perm (repeat_pair hu T_good) hd.le (List.Perm.swap ..)] at h₁
    exact h₁
  have h₁ := step r hr
  have h₂ := mixed_nonneg (I:=P) (repeat_pair (jet_good.mul (S_good.pow 3120000)) S_good) hd.le
  have h₃ : 276800 * mixed P [S,T] ≤ mixed P [S,stageBox] := by
    rw [mixed_perm (repeat_pair S_good T_good) hd.le (List.Perm.swap ..),
      mixed_perm (repeat_pair S_good hu) hd.le (List.Perm.swap ..),full_face,
      mixed_plus (J:=P) (L:=[S]) (by simpa [ProperList] using S_good) hd.le
        (jet_good.mul (S_good.pow 3120000)) T_good 276800]
    push_cast
    linarith only [h₂]
  simp only [edgeCost,List.replicate_one] at hy
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < u by exact_mod_cast hn)
  linarith only [hh,h₁,hy,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) r)]

theorem broad_local (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5516) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim P = 2) (hb : dim (base (n:=4) P) = 1) (hz : On g w₀ P Γ)
    (u m d a₁ r : ℕ) (q : ℚ) (hd' : 2*m+2 ≤ d) (hc : d < p7000)
    (h₀ : u*d ≤ 88024) (h₁ : u*(2*m+2) ≤ 28896) (h₂ : u*a₁ ≤ 3120000+r)
    (ha : 0 < a₁) (hn : 0 < u) (hi : a₁ < Γ.card)
    (hy : 88024 * edgeCost T P 1 + (r:ℚ)*(88024/276800)*edgeCost S P 1 ≤ (u:ℚ)*q)
    (hx : 0 ≤ q) (hm : q+1 < grantSize d m a₁) :
    (Γ.card:ℚ) ≤ 263461*q := by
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
set_option maxHeartbeats 10000000 in
theorem broad_fee (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5516) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim P = 2) (ht : dim (jetIdeal P) = 1) (hi : dim (removeOne 3 P) ≠ 2)
    (hz : On g w₀ P Γ) (hc : edgeCost T P 1 ≤ 35650000) :
    (Γ.card:ℚ) ≤ 14860000000 * edgeCost S P 1 + 29300000 * edgeCost T P 1 := by
  have h₂ := edge_nn (d:=1) S_good hd
  obtain ⟨hb,h₀⟩ := trace_reverse hp hd ht hi
  by_cases hΓ : 200000 < Γ.card
  case neg =>
    have h₃ : (Γ.card:ℚ) ≤ 200000 := by exact_mod_cast (not_lt.mp hΓ)
    linarith only [h₃,h₀,h₂]
  have step (u m d a₁ r : ℕ) (q : ℚ) := broad_local pk hh hs hp hd hb hz u m d a₁ r q
  by_cases hR : 4346634*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 247 57 356 12631 0 (356372470/1000000*edgeCost T P 1+0/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 4346634*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1963682*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 497 28 177 78111 35701167 (177110664/1000000*edgeCost T P 1+22843415435/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 1963682*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1395930*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 602 23 146 103684 59297768 (146219270/1000000*edgeCost T P 1+31323975060/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 1395930*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1156360*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 656 21 134 119651 75371056 (134182927/1000000*edgeCost T P 1+36537243108/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 1156360*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1021847*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 688 20 127 130413 86604144 (127941861/1000000*edgeCost T P 1+40029968596/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 1021847*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 914811*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 687 20 128 123755 81899685 (128128094/1000000*edgeCost T P 1+37910586956/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 914811*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 773997*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 758 18 116 161512 119306096 (116126650/1000000*edgeCost T P 1+50052807598/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 773997*edgeCost T P 1 := (lt_of_not_ge hR).le
  have hv := step 792 17 111 178485 138240120 (111141415/1000000*edgeCost T P 1+55506511662/1000000*edgeCost S P 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
      (by norm_num [grantSize]; linarith only [hc,h₀,hL])
  linarith only [hv,h₀,h₂]
theorem trace_forward (hp : P.IsPrime) (hd : dim P = 2) (ht : dim (jetIdeal P) = 1)
    (hi : dim (removeOne 3 P) = 2) : jetMass P ≤ edgeCost S P 1 := by
  have he := trace_area hp hd ht hi (.inl rfl)
  rwa [segment,←S_varied] at he
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedBroad

section UnitRevisedDropped
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {h : ℕ} {J : Ideal R}
structure Interval (z τ μ E : ℚ) : Prop where
  live : 0 ≤ τ
  order : τ < z
  limit : ∃ m, z < m ∧ m < μ ∧
    house*E^2*(1673/10000) ≤ 40000000 * (m-z+1673/10000*(z-τ)) * (z-τ)

theorem Quick.small (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows)
    (sd : Interval z τ (value M) E) : area5 P 3 ≤ 40000000 := by
  obtain ⟨hs,hg,m,hz,hu,hc⟩ := sd
  have hh := speed (I₀:={P}) (J₀:=∅) ss hs hg.le hz hu
    (by simpa using hf) (by simp)
  simp only [sum_singleton,sum_empty,mul_zero,add_zero,fiveCost] at hh
  have hp := house_pos
  have he := ss.scale.large
  have ht := sub_pos.mpr hg
  have hm := sub_pos.mpr hz
  have hv : 0 < (m-z+1673/10000*(z-τ)) * (z-τ) := by positivity
  apply le_of_mul_le_mul_left _ hv
  have h₀ : house * E ^ (5-3-divLevel P) ≤ house * E^2 := by
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    unfold divLevel
    split
    · simp only [show 5-3-1=1 from rfl,pow_one]
      have hh := ss.scale.ratio
      have h₁ : 1 ≤ E := by
        have hw : C ≤ G := by
          have h₀ := ss.weights.high 3
          rw [ss.weights.first] at h₀
          exact h₀
        have h₀ : (C:ℚ) ≤ G := by exact_mod_cast hw
        rw [hh] at h₀
        have hpos : (0:ℚ) < C := by exact_mod_cast ss.scale.pos
        nlinarith only [hpos,h₀]
      nlinarith
    exact le_rfl
  have hpos : 0 < house * E ^ (5-3-divLevel P) := by positivity
  rw [show area5 P 3/(house*E^(5-3-divLevel P))*(z-τ) =
    area5 P 3*(z-τ)/(house*E^(5-3-divLevel P)) by ring,←mul_div_assoc] at hh
  have h₁ := (div_le_iff₀ hpos).mp hh
  linarith only [h₁,hc,mul_le_mul_of_nonneg_right h₀ (by norm_num : (0:ℚ) ≤ 1673/10000)]
theorem Quick.axis_light (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hd : dim (jetIdeal P) = 3) : TwoLight P := by
  by_contra hn
  have h := jet_cost hf.prime hn (hf.dimP.trans hd.symm)
  rw [jetMass_top hf.prime hd,hf.dimP] at h
  have he := h.trans (hf.small ss sd)
  norm_num [p7000,Dual.V] at he
theorem Quick.linked_light (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hd : dim (jetIdeal P) = 2) : OneLight P := by
  by_contra hn
  have h := double_seed_price hf.prime hf.dimP hd hn
  have he := (mul_le_mul_of_nonneg_left (jetMass_floor hf.prime)
    (mul_nonneg (mul_nonneg (by norm_num) (show 0 ≤ Settlement.B by norm_num [Settlement.B])) (Nat.cast_nonneg _))).trans
    (h.trans (hf.small ss sd))
  norm_num [hd,p7000,Settlement.B] at he
theorem Quick.is_parent (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hs : seedIdeal P = ⊥) (hv : Nonconstant P 0) (hd : dim (jetIdeal P) ≠ 1) :
    ∃ axis, Parent P axis := by
  have hh := jet_dimension hf.prime
  have he := hf.dimP
  have : dim (jetIdeal P) = 2 ∨ dim (jetIdeal P) = 3 := by omega
  rcases this with h | h
  · exact ⟨false,hf.prime,he,hs,hv,h,hf.linked_light ss sd h⟩
  exact ⟨true,hf.prime,he,hs,hv,h,hf.axis_light ss sd h⟩
theorem Quick.nograph (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hs : Nonconstant P 3) (hm : P ≤ stamp g w₀ z₀) : pEquation ∉ P := by
  intro he
  have h₀ : area5 P 3 ≤ 42468807 := by
    exact (hf.small ss sd).trans (by norm_num)
  have h := graph_minimum (d:=2) hf.prime hf.dimP hs he hm
  have hh := (mul_le_mul_of_nonneg_left h (show 0 ≤ Settlement.B by norm_num [Settlement.B])).trans
    ((edge_t hf.dimP).trans h₀)
  norm_num [p7000,Settlement.B] at hh
theorem Quick.dependent_count (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hi : seedIdeal P ≠ ⊥) (hs : Nonconstant P 3) (hz : On g w₀ P Γ) :
    (Γ.card:ℚ) ≤ 371882391 * area5 P 3 := by
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · simpa using mul_nonneg (show (0:ℚ) ≤ 371882391 by norm_num)
      ((show (0:ℚ) ≤ (14448/88024)^3 by positivity).trans (area5_floor hf.prime hf.dimP))
  have he := hf.nograph ss sd hs (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hz z hz' _ h)
  have hh := surface_charge hf.prime hf.dimP hi he hz
  have hl := (edge_three hf.prime hf.dimP hs).1
  have ht := edge_t (d:=2) hf.dimP
  norm_num [p7000,Settlement.A,Settlement.B] at hh hl ht
  linarith only [hh,hl,ht,Nat.cast_nonneg (α:=ℚ) Γ.card]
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
theorem Quick.jet_min (hf : Quick N C z τ P) (ht : dim (jetIdeal P) = 1) (hs : Nonconstant P 3) :
    600 * jetMass P ≤ area5 P 3 := by
  have h := mass_two_extra hf.prime hf.dimP ht
  obtain ⟨h₁,h₂⟩ := edge_three hf.prime hf.dimP hs
  norm_num [Settlement.A,Settlement.B] at h₁ h₂
  linarith only [h₁,h₂,h,jetMass_nn P]
theorem two_one (hv : TwoLight P) : OneLight P := by
  by_contra hn
  obtain ⟨F,hF,H,_,hh⟩ := hv
  obtain ⟨h₀,h₁⟩ := one_free hn hF
  exact hh (P.sub_mem (P.mul_mem_right _ h₀) (P.mul_mem_right _ h₁))

theorem fixed_at_zero (hz : On g w₀ P Γ) (hu : ¬ Nonconstant P 0)
    (p : Ruling.Tuned.Agreement g w₀ Δ h) (hΓ : Γ ⊆ Δ) :
    (Γ.card:ℚ) ≤ 1 := by
  obtain ⟨r,B,V,F,a,hp,_⟩ := p
  obtain ⟨c,hc⟩ := not_forall_not.mp hu
  have he (z) (hx : z ∈ Γ) : point g w₀ z 0 = c := by
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hz z hx _ hc
  suffices Γ.card ≤ 1 by exact_mod_cast this
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact hp.inj (hΓ hx) (hΓ hy) (Ruling.Tuned.embed_injective ((he x hx).trans (he y hy).symm))
theorem Quick.others (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hs : Γ ⊆ Δ) (hz : On g w₀ P Γ)
    (hb : ¬ ∃ axis, Parent P axis) : (Γ.card:ℚ) ≤ extra3 P := by
  have h₀ := area5_floor hf.prime hf.dimP
  have h₁ : 0 ≤ area5 P 3 := by linarith only [h₀]
  have h₂ : 6700000 * area5 P 3 ≤ extra3 P := by
    unfold extra3
    split <;> linarith only [h₁]
  have h₃ : 1 ≤ extra3 P := by linarith only [h₀,h₂]
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₃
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
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedDropped

section UnitRevisedLines
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {j₁ i₁ : Bin} {cost e h : ℕ} {D : Settlement.Frame}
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
theorem Late.line_others (hl : Late N C D.gate P 1 median) (ss : WindowSurvey N G C D.slope rows)
    (s : D.safe cost) (hm : D.mass < value M) (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hs : Γ ⊆ Δ)
    (hz : On g w₀ P Γ) (hb : ¬ Line P) : (Γ.card:ℚ) ≤ 61/10 * area5 P 1 := by
  have h₀ := area5_floor hl.prime hl.dimP
  have h₁ : 1 ≤ 61/10 * area5 P 1 := by linarith only [h₀]
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · exact le_trans (by simp) h₁
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₁
  by_cases h₃ : Nonconstant P 3
  case neg => exact (single_s hz h₃).trans h₁
  by_cases h₄ : Nonconstant P 4
  case neg => exact (single_t hz h₄).trans h₁
  have hn : ¬TwoLight P := fun h => hb ⟨hl.prime,hl.dimP,hv,h₃,h₄,h⟩
  have hv' := jet_low_dim hl.prime hv (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hz z hz' _ h)
  have hd := le_antisymm ((jet_dimension hl.prime).1.trans hl.dimP.le) hv'
  have hu := jet_cost hl.prime hn (hl.dimP.trans hd.symm)
  rw [hl.dimP] at hu
  have h₂ : area5 P 1 ≤ 8700000000000 := by
    have hh := line_limit (A₀:={P}) ss s hm (by simpa using hl)
    simp only [sum_singleton] at hh
    obtain ⟨_,_,_,_,_,_,_,_,_,hs,_⟩ := s
    norm_num [Settlement.scale] at hs
    linarith only [hh,hs]
  norm_num [p7000] at hu
  have hc := jet_count pk ht.high hs hl.prime hd hz (by linarith only [hu,h₂])
  linarith only [h₀,hu,hc]
theorem Assignment.lines (sel : Assignment N C (gateTime j₁) g w₀ Γ cut)
    (ss : WindowSurvey N G C (e/1000) rows) (s : (Settlement.mkFrame M e i₁ j₁).safe cost)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) :
    ((failsLine Γ cut).card:ℚ) ≤ 33/1000*Settlement.scale := by
  let D := Settlement.mkFrame M e i₁ j₁
  have hgate : median < D.gate := by
    rw [show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]]
    exact s.2.2.1.trans (Settlement.Frame.ordered s).2.2.1
  have hm := Settlement.Frame.mass_upper s
  let B₀ := failsLine Γ cut
  let R₀ := B₀.image cut
  have hh (P) (hP : P ∈ R₀) : Late N C D.gate P 1 median ∧ ¬Line P := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hd,hb⟩ := mem_filter.mp hz
    have h := (sel.has z hz).late hgate (by omega)
    rw [hd] at h
    exact ⟨h,hb⟩
  have hl := line_limit (A₀:=R₀) ss s hm (fun i hi => (hh i hi).1)
  rw [←fiber_sum (I₀:=R₀) B₀ cut (fun i hi => mem_image_of_mem _ hi)]
  have hs : B₀ ⊆ Γ := Finset.filter_subset ..
  calc
    _ ≤ ∑ i ∈ R₀, 61/10 * area5 i 1 := sum_le_sum fun i hi =>
      (hh i hi).1.line_others ss s hm pk ht (fun _ hz => hs (fiber_mem.mp hz).1)
        (sel.fiber_on hs) (hh i hi).2
    _ ≤ _ := by
      rw [←mul_sum]
      obtain ⟨_,_,_,_,_,_,_,_,_,hs,_⟩ := s
      exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans hs
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedLines

section UnitRevisedSurplus
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {h : ℕ} {D : Settlement.Frame}
theorem still_static (hp : P.IsPrime) (hd : dim (jetIdeal P) = 2)
    (hz : On g w₀ P Γ) (hs : Γ ⊆ Δ) (hx : jetMass P < 11)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hn : 264940000000000000 = Δ.card) (ht : Span72 h) :
    (Γ.card:ℚ) ≤ Ruling.Tuned.trimRate 84060 * jetMass P ^ 3 := by
  obtain ⟨f,hf,he⟩ := prime_view hp jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  change Prime (fromJet f) at hf
  change jetIdeal P = Ideal.span {f} at he
  have hv : fromJet f ∈ P := by
    change f ∈ jetIdeal P
    rw [he];exact Ideal.mem_span_singleton_self _
  have hnz : f ≠ 0 := fun h => hf.ne_zero (by rw [h,map_zero])
  have hh : jetMass P = staticFee slots (fromJet f) := by
    rw [jetMass,deg,hd,he,List.replicate_succ,List.replicate_one,jet_area_eq hnz];ring
  rw [hh] at hx ⊢
  exact Ruling.Tuned.static_tuned pk hn ht hf (fixed_jet f) hx hs (fun z h => hz z h _ hv)

theorem defective (hp : P.IsPrime) (hd : dim P = 2) (hm : ¬ TwoLight P)
    (hj : dim (jetIdeal P) = 2)
    (hz : On g w₀ P Γ) (hs : Γ ⊆ Δ)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hn : 264940000000000000 = Δ.card) (ht : Span72 h)
    (h₁ : area5 P 2 ≤ D.surfaces) (h₂ : D.surfaces < 11*Settlement.p) :
    (Γ.card:ℚ) ≤ D.rate * area5 P 2 := by
  have hm' := jet_cost hp hm (hd.trans hj.symm)
  rw [hd] at hm'
  have hx := jetMass_nn P
  have hp₀ : 0 < Settlement.p := by norm_num [Settlement.p]
  have he : jetMass P ≤ D.surfaces/Settlement.p := by
    apply (le_div_iff₀ hp₀).mpr
    rw [mul_comm]
    exact hm'.trans h₁
  have hy : jetMass P < 11 := he.trans_lt ((div_lt_iff₀ hp₀).mpr h₂)
  have hv := still_static hp hj hz hs hy pk hn ht
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 2) hx
  rw [←pow_succ] at hb
  have hr : 155/100000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p ≤ D.rate :=
    le_max_right _ _
  have hc : Ruling.Tuned.trimRate 84060 ≤ 155/100000*Settlement.scale := by
    norm_num [Ruling.Tuned.trimRate,Dual.V,Settlement.scale]
  calc
    _ ≤ _ := hv
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (pow_nonneg hx 3)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num [Settlement.scale] : (0:ℚ) ≤ 155/100000*Settlement.scale)
    _ = (155/100000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p)*(Settlement.p*jetMass P) := by field_simp
    _ ≤ _ := mul_le_mul hr hm' (mul_nonneg hp₀.le hx)
      ((show (0:ℚ) ≤ 14175 by norm_num).trans (le_max_left _ _))

def includeSide (P : Ideal R) : Prop := Nonconstant P 3 ∧ Nonconstant P 4 ∧ OneLight P
def bothFees (J : Ideal R) := 14860000000 * edgeCost S J 1 + 29300000 * edgeCost T J 1
def budgetSide (D : Settlement.Frame) (J : Ideal R) :=
  D.rate * area5 J 2 + if includeSide J then bothFees J else 0

theorem surplus (hp : P.IsPrime) (hd : dim P = 2)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hn : 264940000000000000 = Δ.card)
    (hs : Γ ⊆ Δ) (hz : On g w₀ P Γ) (hb : ¬ Surface P)
    (ha : area5 P 2 ≤ D.surfaces) (hc : D.surfaces < 11*Settlement.p)
    (h₅ : includeSide P → edgeCost S P 1 ≤ 3160590)
    (h₆ : includeSide P → edgeCost T P 1 ≤ 35650000) :
    (Γ.card:ℚ) ≤ budgetSide D P := by
  have h₀ := area5_floor hp hd
  have h₃' := area5_nn P 2
  have ht' := edge_nn (d:=1) T_good hd
  have hs' := edge_nn (d:=1) S_good hd
  have h₁ : D.rate * area5 P 2 ≤ budgetSide D P := by
    apply le_add_of_nonneg_right
    split
    · unfold bothFees; positivity
    exact le_rfl
  have h₄' : 14175 * area5 P 2 ≤ D.rate * area5 P 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) h₃'
  have h₂ : 1 ≤ budgetSide D P := by norm_num at h₀; linarith only [h₀,h₁,h₄']
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · exact le_trans (by simp) h₂
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₂
  by_cases h₃ : Nonconstant P 3
  case neg => exact (single_s hz h₃).trans h₂
  by_cases h₄ : Nonconstant P 4
  case neg => exact (single_t hz h₄).trans h₂
  have hh₀ : P ≤ stamp g w₀ z := fun _ h => hz z hz' _ h
  have he := jet_low_dim hp hv hh₀
  have hj := (jet_dimension hp).1.trans hd.le
  by_cases hh : TwoLight P
  · have hi : includeSide P := ⟨h₃,h₄,two_one hh⟩
    have h₇ : seedIdeal P ≠ ⊥ := fun h => hb ⟨hp,hd,h,hv,hh⟩
    have hf : pEquation ∉ P := by
      intro he
      have hx := (graph_minimum (d:=1) hp hd h₃ he hh₀).trans (h₆ hi)
      norm_num [p7000] at hx
    have hu := edge_charge (d:=1) hp hd h₇ hf hz
    rw [budgetSide,if_pos hi,bothFees]
    norm_num [p7000] at hu
    linarith only [hu,ht',hs',h₄',h₃']
  by_cases hf : dim (jetIdeal P) = 2
  · exact (defective hp hd hh hf hz hs pk hn ht ha hc).trans h₁
  have h₈ : dim (jetIdeal P) = 1 := by omega
  by_cases hL : OneLight P
  case neg =>
    have hy := seed_price (n:=p7000) hp (by rw [hd,h₈]) (.inr ⟨rfl,hL⟩)
    rw [hd] at hy
    norm_num [p7000,Settlement.B] at hy
    norm_num [Settlement.p] at hc
    have ht' := jet_count pk ht.high hs hp h₈ hz (by linarith only [ha,hc,hy])
    linarith only [hy,ht',h₄',h₁,h₃']
  have hi : includeSide P := ⟨h₃,h₄,hL⟩
  rw [budgetSide,if_pos hi,bothFees]
  by_cases hI : dim (removeOne 3 P) = 2
  · have hv' := trace_forward hp hd h₈ hI
    have hu := jet_count_four pk ht.high hs hp h₈ hz (hv'.trans ((h₅ hi).trans (by norm_num)))
    linarith only [hu,h₄',h₃',hv',ht',hs']
  have hu := broad_fee pk ht.high hs hp hd h₈ hI hz (h₆ hi)
  linarith only [hu,h₄',h₃']
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedSurplus

section UnitRevisedInterval
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Settlement

def screen (d : Settlement.Frame) :=
  house*d.slope^2*(1673/10000) ≤
    40000000 * (d.mass-d.gate+1673/10000*(d.gate-d.stop)) * (d.gate-d.stop) ∧ d.surfaces < 11*Settlement.p
instance (d : Settlement.Frame) : Decidable (screen d) := by unfold screen;infer_instance
def checkList (ls : List Bin) (M e : ℕ) :=
  ls.all fun i => ls.all fun j =>
    if i.lo = j.lo ∨ i.hi = j.lo then decide (screen (mkFrame M e i j)) else true
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
def check (k M e : ℕ) := checkList (lane k) M e
theorem certified0 : check 0 11912438 15959 = true := by decide +kernel
theorem certified1 : check 1 12176043 16374 = true := by decide +kernel
theorem certified2 : check 2 12559854 17555 = true := by decide +kernel
theorem certified3 : check 3 12096628 16095 = true := by decide +kernel
theorem certified4 : check 4 13706000 10751 = true := by decide +kernel
open Atlas71.Physical.Mixed.Numeric (band panel)
theorem certified (h m : ℕ) : check (band h m) (panel h m).mass (panel h m).slope = true := by
  unfold Atlas71.Physical.Mixed.Numeric.band Atlas71.Physical.Mixed.Numeric.panel
  split_ifs
  · exact certified0
  · exact certified1
  · exact certified2
  · exact certified3
  · exact certified4
variable {k e f : ℕ} {i j : Bin} {L : Layers (value M)}
variable {ls : List Bin} {limit : ℕ}
theorem envelope (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true) :
    (mkFrame M e i j).surfaces < 11*Settlement.p := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
  have he : i.lo = j.lo ∨ i.hi = j.lo := s.located.adjacent.imp (fun h => congrArg Bin.lo h) id
  have hw : screen (mkFrame M e i j) := by simpa only [ite_eq_left he,decide_eq_true_eq] using h
  exact hw.2

theorem pay_interval (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true) :
    Interval (gateTime j) (value i.stop) (value M) ((e:ℚ)/1000) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
  have he : i.lo = j.lo ∨ i.hi = j.lo := s.located.adjacent.imp (fun h => congrArg Bin.lo h) id
  have hw : screen (mkFrame M e i j) := by simpa only [ite_eq_left he,decide_eq_true_eq] using h
  obtain ⟨_,_,h₀,h₁,_⟩ := Frame.ordered hs
  exact ⟨h₁.le,h₀,_,hs.2.2.2.2.1,Frame.mass_upper hs,hw.1⟩

def jobs (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (Γ : Finset K) (cut : K → Ideal R) :=
  lineBill (kids (keepOnly N C i Γ cut) cut) (fun a => closeTime i N C (seating N C i a))

def paid (d : Settlement.Frame) := d.j*d.blend 0+d.reserve*d.blend d.stop

theorem cost_bound (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (sel : Assignment N C (gateTime j) g w Γ cut) {h : ℕ}
    (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (loss : ℚ)
    (hl : (mkFrame M e i j).trim ≤ loss)
    (hw : TagShadow N C (gateTime j) (304/100) → ceilingFee (mkFrame M e i j) ≤ loss) :
    ((pointsOnly Γ cut).card+(drops N C i Γ cut).card+((divisors Γ cut).card:ℚ)+jobs N C i Γ cut)/scale ≤
      paid (mkFrame M e i j)+loss := by
  let d := mkFrame M e i j
  have hd : d.safe limit := hs
  have hwin := pay_interval s hs ok
  have hs₀ : median < value i.stop := by
    have h₀ := hd.2.2.1
    change mid < value i.stop at h₀
    exact lt_of_eq_of_lt (by norm_num [median,mid,value,rat]) h₀
  have hsg : value i.stop < gateTime j := hwin.order
  have hgd : gateTime j < d.mass := hd.2.2.2.2.1
  have hμ : d.mass < value M := Frame.mass_upper hs
  have h₀ : house*d.slope^3/(lastAt*beginAt*median*gateTime j) ≤ d.j*scale := by
    have hx : lastAt = Settlement.last := by norm_num [lastAt,Settlement.last]
    have hy : beginAt = Settlement.start := by norm_num [beginAt,Settlement.start,value,rat]
    have hz : median = Settlement.mid := by norm_num [median,Settlement.mid,value,rat]
    rw [hx,hy,hz]
    exact Frame.points_allow hd
  have h₁ : 2*(house*d.slope^2*710000000/(gateTime j-lastAt)) ≤ d.j*scale := by
    rw [show lastAt = Settlement.last by norm_num [lastAt,Settlement.last]]
    exact Frame.curves_allow hd
  have hx := (sel.keep hs₀).mixed_bill s.survey hsg h₀ h₁ hgd hμ
    (p₁:=d.firstPay) (by
      change d.firstPay*scale ≤ d.j*scale*((d.mass-d.gate)/d.mass)
      unfold Frame.firstPay
      exact le_of_eq (by ring)) (Frame.blend_first hd)
  obtain ⟨hₐ,hb,hc⟩ := Frame.reserve_allow hd
  have hy := sel.quick_bill s.survey hsg.le
    (fun _ hP ha _ ht hz => hP.others s.survey hwin u hh ht hz ha)
    hgd hμ hₐ hb hc (w:=d.secondPay) (by
      change d.secondPay ≤ d.reserve*((d.mass-d.gate)/(d.mass-d.stop))
      unfold Frame.secondPay
      exact le_of_eq (by ring)) (Frame.blend_second hd)
  have hz := divisor_total s.survey s.bounded sel u hh hn hd.2.1 d hd.2.2.2.2.2.1 loss hl hw
  rw [div_le_iff₀ Frame.scale_pos] at hz ⊢
  change ((pointsOnly Γ cut).card:ℚ)+jobs N C i Γ cut+d.firstPay*scale*loadFour Γ cut d.slope ≤
    d.j*d.blend 0*scale at hx
  change ((drops N C i Γ cut).card:ℚ)+d.secondPay*scale*loadFour Γ cut d.slope ≤
    d.reserve*d.blend d.stop*scale at hy
  change ((divisors Γ cut).card:ℚ) ≤ (d.pay*loadFour Γ cut d.slope+loss)*scale at hz
  change _ ≤ (paid d+loss)*scale
  unfold paid
  unfold Frame.pay at hz
  linarith only [hx,hy,hz]
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedInterval

section UnitRevisedProject
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {l₀ : Projection} {j₁ : Bin}
open MvPolynomial (pderiv)
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
namespace Projected
variable (l₀)
variable {s r₁ : ℚ} {n : ℕ}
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
    (ht : Later N C P 1 z s b r₁) (a : ℚ)
    (hm : M₁.IsPrime) (h : M₁ < l₀.image P) (hu : dim M₁ < 4) :
    childFloor a z s r₁ (dim M₁) ≤ height N l₀.π (unitC C) M₁ := by
  have hl := l₀.lift_strict hp hi h
  have hh := dim_strict (hm.comap l₀.π) hl hp.ne_top
  rw [hd,l₀.shift hm] at hh
  have h₀ : 2 ≤ dim M₁ := by omega
  interval_cases he : dim M₁
  · exact ht.2.2.1 _ (hm.comap _) hl (by rw [l₀.shift hm,he])
  exact ht.2.1 _ (hm.comap _) hl (by rw [l₀.shift hm,he])
theorem edge_eq (hp : P.IsPrime) (hi : independent l₀.e P) (hd : dim P = 2)
    (hw : stageBox = «Y» * l₀.v^l₀.m * l₀.u^n) (hs : mixed P [l₀.u,l₀.u] = 0) :
    deg (l₀.image P) l₀.D = 88024 * edgeCost l₀.u P 1 := by
  have he := l₀.dimension hp hi
  rw [hd] at he
  have hj : dim (l₀.image P) = 1 := Nat.succ.inj he
  have hf := jet_good.mul (l₀.gv.pow l₀.m)
  have hh := l₀.proj hp hi (L:=[«Y» * l₀.v^l₀.m]) (by simpa [ProperList] using hf) hd.le
  rw [deg,hj,Projection.D,l₀.frame,edgeCost,List.replicate_one,List.replicate_one,hw]
  rw [mixed_perm (repeat_pair l₀.gu (hf.mul (l₀.gu.pow n))) hd.le (List.Perm.swap ..),
    mixed_plus (L:=[l₀.u]) (by simpa [ProperList] using l₀.gu) hd.le hf l₀.gu,
    hs,mixed_perm (repeat_pair hf l₀.gu) hd.le (List.Perm.swap ..),hh,List.map_cons,List.map_nil]
  unfold Projection.image
  ring
end Projected
def sideCost (l : Projection) (E : ℚ) (P : Ideal R) := edgeCost l.u P 1 / (4*l.β*Dual.V*E^2)
def sideRent (l : Projection) (E : ℚ) (P : Ideal R) := (median-beginAt)*sideCost l E P
structure Side (N : Net Ω (Fin 5)) (C : ℕ) (j₁ : Bin) (l : Projection) (P : Ideal R) : Prop where
  pick : Pick N C (gateTime j₁) P
  size : dim P = 2
  light : OneLight P
  free : independent l.e P
  edge : deg (l.image P) l.D = 88024 * edgeCost l.u P 1
theorem side_left (h : Pick N C (gateTime j₁) P) (hd : dim P = 2) (hs : Nonconstant P 3)
    (hh : OneLight P) : Side N C j₁ firstProjection P := by
  have hi : independent firstProjection.e P := independent_slotsS h.prime hs
  exact ⟨h,hd,hh,hi,Projected.edge_eq firstProjection h.prime hi hd (n:=3120000) other_face (first_square h.prime hd hs)⟩
theorem side_right (h : Pick N C (gateTime j₁) P) (hd : dim P = 2) (hs : Nonconstant P 4)
    (hh : OneLight P) : Side N C j₁ secondProjection P := by
  have hi : independent secondProjection.e P := independent_slotsT h.prime hs
  exact ⟨h,hd,hh,hi,Projected.edge_eq secondProjection h.prime hi hd (n:=276800) full_face (T_square h.prime hd hs)⟩
namespace Side
variable (q₀ : Side N C j₁ l₀ P)
include q₀
theorem cost_nn (he : 0 < E) : 0 ≤ sideCost l₀ E P := by
  have := l₀.β_pos
  have := Dual.V_pos
  exact div_nonneg (edge_nn l₀.gu q₀.size) (by positivity)
theorem rent_nn (he : 0 < E) : 0 ≤ sideRent l₀ E P :=
  mul_nonneg (sub_nonneg.mpr begin_lt.le) (q₀.cost_nn he)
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
    Site N l₀.π l₀.D (unitC C) l₀.W 4 (l₀.image P) (baseTime beginAt (value 170000) 1)
      (sideCost l₀ E P) 1 (childFloor a beginAt (value j₁.gap) (median-beginAt)) := by
  have ht := q₀.pick.later (by rw [q₀.size];decide) q₀.size.le (q₀.pick.over 3 (by decide))
  rw [rankKid,q₀.size,show 2-1=1 from rfl] at ht
  have hp := q₀.pick.prime
  exact ⟨Nat.succ.inj ((l₀.dimension hp q₀.free).trans q₀.size),q₀.cost_nn hs.large,
    ⟨_,Projected.surface_probe l₀ q hp q₀.free q₀.size q₀.light,(q₀.price_eq hs).le⟩,
    (l₀.height_eq hp q₀.free).le.trans ht.1,fun _ => Projected.surface_depth l₀ hp q₀.free q₀.size ht a⟩
end Side
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedProject

section UnitRevisedDuplex
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {ls : List Bin} {limit : ℕ}
variable {i j : Bin} {k f : ℕ} {p₁ : Projection} {L : Layers (value M)}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

theorem clock_control (s : Selection N G C E L f ls i j)
    (hp : p₁ = firstProjection ∨ p₁ = secondProjection)
    (hF : Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
    (I₀ : Finset (Ideal R)) (u ℓ : Ideal R → ℚ)
    (hn : ∀ a ∈ I₀, Pick N C (gateTime j) a ∧ independent p₁.e a ∧ rankKid a ≤ 1)
    (hq : ∀ a ∈ I₀, ∀ t : ℚ, Site N p₁.π p₁.D (unitC C) p₁.W 4 (p₁.image a)
      (baseTime beginAt (value 170000) (rankKid a)) (u a) (rankKid a) (childFloor t beginAt (value j.gap) (ℓ a)))
    (hh : ∀ a ∈ I₀, 0 ≤ ℓ a ∧ ℓ a ≤ value (i.stop-215000)) :
    (∑ a ∈ I₀, share (value 170000) (rankKid a) (ℓ a) (u a)) < rat 200 i.hi := by
  obtain ⟨hg,hc,h₁,h₂⟩ := clock_range s.located.valid'
  have hmon : value (i.stop-215000) ≤ value (j.stop-215000) :=
    Dual.val_le.mpr (Nat.sub_le_sub_right s.located.stop _)
  have hw : p₁.AtClock N C L beginAt (value j.gap) (value (j.stop-215000)) (value 170000)
      (∑ a ∈ I₀, share (value 170000) (rankKid a) (ℓ a) (u a)) := by
    intro i₀ hi hR j₀ d hj he hd hu
    refine hF.clock.child_layer_clock (L:=p₁.image) (U:=I₀) (q:=u) (k:=rankKid) (ℓ:=ℓ)
      hj hd he hu hg hc (h₁.trans h₂) (Dual.val_nn _)
      (fun a ha b hb h => (hn a ha).1.antichain (hn b hb).1
        (p₁.compare (hn a ha).1.prime (hn a ha).2.1 (hn b hb).1.prime (hn b hb).2.1 h))
      ?_ (fun a ha => (hn a ha).2.2) (fun a ha => (hh a ha).1) (fun a ha => (hh a ha).2.trans hmon)
    intro a ha
    rw [hd.volume]
    exact hq a ha _
  by_contra! hu
  apply s.located.upper
  have hw' := hw.weaken hg hc hu
  rcases hp with rfl|rfl
  · exact Or.inl hw'
  exact Or.inr hw'

theorem span_stop (ht : median < value i.stop) : median-beginAt ≤ value (i.stop-215000) := by
  have hc : 215000 ≤ i.stop := Dual.val_le.mp (begin_lt.trans ht).le
  refine (sub_le_sub ht.le le_rfl).trans ?_
  unfold beginAt value rat
  rw [Nat.cast_sub hc,sub_div]

theorem side_receipt (s : Selection N G C E L f ls i j)
    (ht : median < value i.stop) (hp : p₁ = firstProjection ∨ p₁ = secondProjection)
    (hF : Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
    (hs : ∀ a ∈ A₀, Side N C j p₁ a) :
    (∑ a ∈ A₀, sideRent p₁ E a) < rat 200 i.hi := by
  have he (a) (ha : a ∈ A₀) : rankKid a = 1 := by rw [rankKid,(hs a ha).size]
  have hc := clock_control s hp hF A₀ (sideCost p₁ E) (fun _ => median-beginAt)
    (fun a ha => ⟨(hs a ha).pick,(hs a ha).free,(he a ha).le⟩)
    (fun a ha t => by rw [he a ha]; exact (hs a ha).site s.survey.weights s.survey.scale t)
    (fun _ _ => ⟨sub_nonneg.mpr begin_lt.le,span_stop ht⟩)
  apply lt_of_eq_of_lt _ hc
  apply sum_congr rfl
  intro a ha
  rw [he a ha]
  rfl

theorem side_total (s : Selection N G C E L f ls i j)
    (ht : median < value i.stop) (hp : p₁ = firstProjection ∨ p₁ = secondProjection)
    (hF : Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
    (hs : ∀ a ∈ A₀, Side N C j p₁ a) :
    (∑ a ∈ A₀, edgeCost p₁.u a 1) ≤ rat 200 i.hi*(4*p₁.β*Dual.V*E^2)/(median-beginAt) := by
  have hh := (side_receipt s ht hp hF hs).le
  simp only [sideRent,sideCost,←mul_sum,←sum_div,←mul_div_assoc] at hh
  have hu := (div_le_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num) p₁.β_pos) Dual.V_pos)
    (pow_pos s.survey.scale.large _))).mp hh
  rw [mul_comm] at hu
  exact (le_div_iff₀ (sub_pos.mpr begin_lt)).mpr hu

theorem Regular.joined (reg : Regular N C i j g w₀ Γ Δ cut) (s : Selection N G C E L f ls i j)
    (hs : ∀ a ∈ A₀, Side N C j firstProjection a) (hn : ∀ a ∈ A₀, ¬ Surface a) :
    reg.children.due firstProjection E + (∑ a ∈ A₀, sideRent firstProjection E a) < rat 200 i.hi := by
  let J₀ := kids Δ cut
  let R₀ := J₀ ∪ A₀
  let ℓ (a : Ideal R) := if a ∈ A₀ then median-beginAt else reg.children.hours a
  let y (a : Ideal R) := if a ∈ A₀ then sideCost firstProjection E a else firstProjection.cost E a (rankKid a)
  have he (a) (ha : a ∈ A₀) : rankKid a = 1 := by rw [rankKid,(hs a ha).size]
  have hdis : Disjoint J₀ A₀ := by
    apply Finset.disjoint_left.mpr
    intro a ha hx
    have h := (reg.kid ha).2.2.2
    rw [he a hx] at h
    exact hn a hx ((h.resolve_left (by omega)).2)
  have hq (a) (ha : a ∈ R₀) : Pick N C (gateTime j) a ∧ independent firstProjection.e a ∧ rankKid a ≤ 1 := by
    rcases mem_union.mp ha with h|h
    · have hh := (reg.kid h).2.2.2
      exact ⟨(reg.kid h).1,firstProjection.child_ind hh,hh.small⟩
    exact ⟨(hs a h).pick,(hs a h).free,(he a h).le⟩
  have hℓ (a) (ha : a ∈ R₀) : 0 ≤ ℓ a ∧ ℓ a ≤ value (i.stop-215000) := by
    unfold ℓ
    split <;> rename_i h
    · exact ⟨sub_nonneg.mpr begin_lt.le,span_stop reg.time⟩
    have ht := (mem_union.mp ha).resolve_right h
    exact ⟨reg.children.nonneg a ht,reg.children.stop a ht⟩
  have hh := clock_control s (p₁:=firstProjection) (Or.inl rfl) s.survey.left R₀ y ℓ hq (by
    intro a ha t
    by_cases h : a ∈ A₀
    · simp only [ℓ,y,if_pos h,he a h]
      exact (hs a h).site s.survey.weights s.survey.scale t
    simp only [ℓ,y,if_neg h]
    have ht := (mem_union.mp ha).resolve_right h
    exact firstProjection.site_child s.survey.weights s.survey.scale (reg.kid ht).2.2.2
      (reg.children.later a ht) t) hℓ
  apply lt_of_eq_of_lt _ hh
  rw [show R₀ = J₀ ∪ A₀ from rfl,sum_union hdis]
  congr 1
  · unfold Auction.Children.due
    apply sum_congr (show reg.children.nodes = J₀ from rfl)
    intro a ha
    have hn := Finset.disjoint_left.mp hdis ha
    simp only [ℓ,y,if_neg hn]
    rfl
  apply sum_congr rfl
  intro a ha
  simp only [ℓ,y,if_pos ha,he a ha]
  rfl
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedDuplex

section UnitRevisedToll
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {ls : List Bin} {limit : ℕ}
variable {i j : Bin} {k f h e : ℕ} {L : Layers (value M)} {I₀ : Finset (Ideal R)} {box : Ideal R → Finset K}
def supplement (I₀ : Finset (Ideal R)) := I₀.filter includeSide
structure Irregular (N : Net Ω (Fin 5)) (C : ℕ) (j : Bin) (I₀ : Finset (Ideal R)) : Prop where
  pick : ∀ J ∈ I₀, Pick N C (gateTime j) J
  dimP : ∀ J ∈ I₀, dim J = 2
  non : ∀ J ∈ I₀, ¬ Surface J
namespace Irregular
variable (q₀ : Irregular N C j I₀)
include q₀
theorem left (h : J ∈ supplement I₀) : Side N C j firstProjection J := by
  obtain ⟨h,hs,hv,ht⟩ := mem_filter.mp h
  exact side_left (q₀.pick J h) (q₀.dimP J h) hs ht
theorem right (h : J ∈ supplement I₀) : Side N C j secondProjection J := by
  obtain ⟨h,hs,hv,ht⟩ := mem_filter.mp h
  exact side_right (q₀.pick J h) (q₀.dimP J h) hv ht
theorem late (sd : median < gateTime j) (h : J ∈ I₀) : Late N C (gateTime j) J 2 median := by
  have he := (q₀.pick J h).late sd (q₀.dimP J h).le
  rwa [q₀.dimP J h] at he
theorem toll (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hd : (Settlement.mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hn : 264940000000000000 = Γ.card)
    (hs : ∀ J ∈ I₀, box J ⊆ Γ) (hz : ∀ J ∈ I₀, On g w₀ J (box J)) :
    (∑ J ∈ I₀, ((box J).card:ℚ)) ≤
      ((∑ i' ∈ supplement I₀, sideRent firstProjection ((e:ℚ)/1000) i') +
       (Settlement.mkFrame M e i j).irregular)*Settlement.scale := by
  let D := Settlement.mkFrame M e i j
  have hc := envelope s hd ok
  have hdt : D.safe limit := hd
  have h₀ : median = Settlement.mid := by norm_num [median,value,rat,Settlement.mid]
  have h₁ : beginAt = Settlement.start := by norm_num [beginAt,value,rat,Settlement.start]
  have h₂ : firstProjection.β = Settlement.B := by norm_num [firstProjection,Projection.β,Settlement.B]
  have h₃ : secondProjection.β = Settlement.A := by norm_num [secondProjection,Projection.β,Settlement.A]
  have h₄ : median < value i.stop := lt_of_eq_of_lt h₀ hd.2.2.1
  have h₅ : median < gateTime j := h₄.trans (Settlement.Frame.ordered hd).2.2.1
  have hx : (∑ i ∈ supplement I₀,edgeCost S i 1) ≤ D.left := by
    have hu := side_total (A₀:=supplement I₀) (p₁:=firstProjection) s h₄ (Or.inl rfl)
      s.survey.left (fun _ h => q₀.left h)
    rw [h₀,h₁,h₂,←mul_assoc,←mul_assoc,←mul_assoc] at hu
    exact hu
  have hy : (∑ i ∈ supplement I₀,edgeCost T i 1) ≤ D.right := by
    have hu := side_total (A₀:=supplement I₀) (p₁:=secondProjection) s h₄ (Or.inr rfl)
      s.survey.right (fun _ h => q₀.right h)
    rw [h₀,h₁,h₃,←mul_assoc,←mul_assoc,←mul_assoc] at hu
    exact hu
  have he : (∑ J ∈ I₀,area5 J 2) ≤ D.surfaces :=
    surface_limit s.survey hd (Settlement.Frame.mass_upper hd) (fun _ h => q₀.late h₅ h)
  obtain ⟨_,_,_,_,_,_,hl,hr,_⟩ := hdt
  have hs' (J) (hJ : J ∈ I₀) (hi : includeSide J) : J ∈ supplement I₀ := mem_filter.mpr ⟨hJ,hi⟩
  have hh : (∑ J ∈ I₀, ((box J).card:ℚ)) ≤ ∑ J ∈ I₀, budgetSide D J := by
    apply sum_le_sum
    intro a ha
    apply surplus (q₀.pick a ha).prime (q₀.dimP a ha) pk ht hn (hs a ha) (hz a ha) (q₀.non a ha)
      ((single_le_sum (f:=fun J => area5 J 2) (fun _ _ => area5_nn ..) ha).trans he) hc
    · exact fun h => (single_le_sum (f:=fun J => edgeCost S J 1)
        (fun _ hj => edge_nn S_good (q₀.left hj).size) (hs' a ha h)).trans (hx.trans hl)
    exact fun h => (single_le_sum (f:=fun J => edgeCost T J 1)
        (fun _ hj => edge_nn T_good (q₀.right hj).size) (hs' a ha h)).trans (hy.trans hr)
  have hy' := mul_le_mul_of_nonneg_left he (show 0 ≤ D.rate from
    (show (0:ℚ) ≤ 14175 by norm_num).trans (le_max_left ..))
  let coeff := (Settlement.mid-Settlement.start)*Settlement.scale/(4*Settlement.B*Settlement.V*D.slope^2)
  have hpay : (∑ a ∈ supplement I₀, sideRent firstProjection D.slope a)*Settlement.scale =
      coeff * ∑ a ∈ supplement I₀, edgeCost S a 1 := by
    simp only [sideRent,sideCost,←mul_sum,←sum_div,h₀,h₁,h₂]
    change (Settlement.mid-Settlement.start)*((∑ a ∈ supplement I₀,edgeCost S a 1)/
      (4*Settlement.B*Settlement.V*D.slope^2))*Settlement.scale = _
    unfold coeff;ring
  have hnon : 0 ≤ ∑ a ∈ supplement I₀, edgeCost S a 1 :=
    sum_nonneg fun a ha => edge_nn S_good (q₀.left ha).size
  have hex : (14860000000-coeff)*(∑ a ∈ supplement I₀, edgeCost S a 1) ≤ D.extra :=
    mul_le_mul (le_max_right ..) hx hnon (le_max_left ..)
  simp only [budgetSide,sum_add_distrib,←sum_filter,bothFees,←mul_sum] at hh
  change _ ≤ ((∑ a ∈ supplement I₀, sideRent firstProjection D.slope a)+D.irregular)*Settlement.scale
  rw [add_mul,hpay,Settlement.Frame.irregular,div_mul_cancel₀ _ Settlement.Frame.scale_pos.ne']
  unfold supplement at *
  linarith only [hh,hy',hex,hy]
end Irregular

def spill (Γ : Finset K) (cut : K → Ideal R) (E : ℚ) :=
  ∑ a ∈ supplement ((failsSurface Γ cut).image cut), sideRent firstProjection E a

theorem Assignment.irregular (sel : Assignment N C (gateTime j) g w₀ Γ cut) :
    Irregular N C j ((failsSurface Γ cut).image cut) := by
  have hh (P) (hP : P ∈ (failsSurface Γ cut).image cut) :
      Pick N C (gateTime j) P ∧ dim P = 2 ∧ ¬Surface P := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hd,hb⟩ := mem_filter.mp hz
    exact ⟨sel.has z hz,hd,hb⟩
  exact ⟨fun i h => (hh i h).1,fun i h => (hh i h).2.1,fun i h => (hh i h).2.2⟩

theorem Assignment.surfaces (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hd : (Settlement.mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hn : 264940000000000000 = Γ.card) :
    ((failsSurface Γ cut).card:ℚ) ≤
      (spill Γ cut (e/1000) + (Settlement.mkFrame M e i j).irregular)*Settlement.scale := by
  let B₀ := failsSurface Γ cut
  have hs : B₀ ⊆ Γ := Finset.filter_subset ..
  rw [←fiber_sum (I₀:=B₀.image cut) B₀ cut (fun i hi => mem_image_of_mem _ hi)]
  exact sel.irregular.toll s hd ok pk ht hn (fun _ _ _ hz => hs (fiber_mem.mp hz).1)
    (fun _ _ => sel.fiber_on hs)

theorem Regular.net_credit (reg : Regular N C i j g w₀ Γ Δ cut)
    (s : Selection N G C E L f ls i j) :
    0 ≤ spill Γ cut E ∧ reg.children.due firstProjection E + spill Γ cut E < rat 200 i.hi := by
  have h := reg.toAssignment.irregular
  exact ⟨sum_nonneg (fun _ hx => (h.left hx).rent_nn s.survey.scale.large),
    reg.joined s (fun _ hx => h.left hx) (fun a hx => h.non a (mem_filter.mp hx).1)⟩
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedToll

section UnitRevisedCredit
set_option autoImplicit false
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Finset Settlement Iris71.Dual
open scoped Classical
variable {ι : Type} {I : Finset ι} {r : ι → Dual.Entry} {s : Scheme}

def spare (k : ℕ) := (lane k).all fun i => decide (100000000 ≤ (fees k i).main)
theorem spare_value {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ lane k) : 1 ≤ value (fees k i).main := by
  have h : spare k = true := by interval_cases k <;> decide +kernel
  have hv : 100000000 ≤ (fees k i).main := of_decide_eq_true (List.all_eq_true.mp h i hi)
  exact (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr hv)

theorem combined {upper : ℕ} {x : ℚ} {y : ℕ} (hc : s.Covers I r)
    (h₀ : 1 ≤ value s.main) (hx : 0 ≤ x)
    (hq : (∑ i ∈ I, (r i).Q)+x ≤ rat 200 upper)
    (hl : (∑ i ∈ I, (s.lots.map (fun a => a.collect (r i))).sum) ≤ budget y) :
    (∑ i ∈ I, (r i).N) + x ≤ budget (s.main * upper * 500000 + y) := by
  have hu := sum_le_sum hc.2
  unfold Scheme.charge at hu
  rw [sum_add_distrib,←mul_sum] at hu
  have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ value s.main from Dual.val_nn s.main)
  have he := mul_le_mul_of_nonneg_right h₀ hx
  have hy : value s.main * rat 200 upper + budget y = budget (s.main * upper * 500000 + y) := by
    unfold budget value rat;push_cast;ring
  rw [←hy]
  linarith only [hu,hh,he,hl]

theorem weighted {k M e : ℕ} {i j : Bin} {card : ℕ} {x : ℚ}
    (hk : k ≤ 4) (hi : i ∈ lane k) (hj : j ∈ lane k) (hadj : i=j ∨ i.hi=j.lo)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : testWindow k M e = true)
    (hc : (fees k i).Covers I r)
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (loss : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame M e i j).bill ∨
      ((card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + wide (mkFrame M e i j)) ∧
      (∀ b ∈ (fees k i).lots, b.Trim (group k i) I r)) :
    card < 264940000000000000 := by
  have hv := verified k hk i hi
  simp only [Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have hu (y : ℕ) := combined (y:=y) hc (spare_value hk hi) hx hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  rcases loss with he|⟨he,ht⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hs
    have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (price k i) := by
      rw [← hv.1]
      exact hu _ (Scheme.total_lots hc.1 hv.2)
    unfold budget at hr
    unfold Settlement.scale at he
    linarith only [hr,hb,he]
  have hw := adjust_of_test ok hi hj hadj
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget ((fees k i).thin (group k i) i.hi) :=
    hu _ (lots_trim hc.1 hv.2 ht)
  unfold adjust at hw
  unfold Settlement.scale at he
  linarith only [hr,he,hw]
end Iris71.Certificate.Corridor.Auction
end
end
end UnitRevisedCredit

section UnitRevisedClosing
set_option autoImplicit false
section
set_option maxRecDepth 16000
noncomputable section
namespace Atlas71.Lift.Mixed7112
open Polynomial Finset K1_14 K1_14_1
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (hasse2 hasse2_mul)
open scoped Classical

open Paired7101
open Koala73.Slices.Soft.Twist (σ)

variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a h : ℕ} {w : K}

set_option maxHeartbeats 2200000 in
theorem simultaneous_tight (c : Chord r g t B V F a w)
    (lo : 951 ≤ h) (hi : h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h ∧ a ≤ B.natDegree) (cap : h ≤ 5516) :
    ∃ m ≤ h, ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m →
      HasMixedLift g w t h τ C := by
  let nh := min h B.natDegree
  have hd : nh ≤ h := min_le_left _ _
  have hh : h ≤ 2*nh := by unfold nh; omega
  obtain ⟨D,hc,hn,hr,m,hm,b⟩ := lift_charts c (show nh ≤ B.natDegree from min_le_right _ _)
  have hdeg : ∀ z ∈ t, (g z).natDegree ≤ 131071+(2*nh-h) := by
    intro z hz
    have hg := c.degree z hz
    unfold nh
    omega
  refine ⟨m,hm.trans hd,fun C τ hl hu ht =>
    ⟨by omega,hu,nh,hd,hh,by omega,hdeg,D,hc,hn,hr,nh-m,by omega,?_⟩⟩
  intro i
  obtain ⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩ := b i
  exact ⟨R,M,S,h₀,h₁,h₂.trans (by omega),h₃,h₄,h₅⟩

end Atlas71.Lift.Mixed7112
end
end

section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Catalog Atlas71.Physical.Mixed
open scoped Classical
variable {g : Decoders} {s : K} {U₀ : Finset K} {h : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}


theorem joint_peak (ht : h ≤ 1165) (hl : 1024 ≤ h) (hu : h ≤ 5516)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178315 ≤ (marks r (g z)).card)
    (he : (a+1024 ≤ B₀.natDegree ∧ 1024 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) :
    ∃ m ≤ h, Tight5 g s U₀ h m ∧
      (h ≤ 1165 → 0 ≤ m → Sextic.Catalog.Price6 g s U₀ h m) ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  have hl0 : 1004 ≤ h := by omega
  have he0 : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h := by omega
  obtain ⟨m,hm,sharp⟩ := Mixed7112.simultaneous_tight ch (show 951 ≤ h by omega) (by omega) hu
  have lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C :=
    fun C τ h₁ h₂ h₃ => sharp C τ h₁ h₂ (by omega)
  refine ⟨m,hm,?_,fun _ _ => Sextic.Uniform.Catalog.schedule.components hl ht hm ch agree he0 lif,sharp⟩
  intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
  have hp := samples72 ch agree he0 (show 970 ≤ h by omega) hu hs
  rw [show tightBand h m = true by unfold tightBand;exact decide_eq_true ⟨ht,Nat.zero_le _⟩]
  by_cases b : 17 ≤ planeB F
  · exact Uniform.Catalog.schedule.price hl ht hm hx hy ha ha' b hb' on₀ hp
      (weight_nn72 h) (weight_ceiling hu) hs ch agree he0 lif law graph light (weight_rate h).le
  have upper : planeB F ≤ 16 := by omega
  by_cases small : m ≤ 820
  · exact Uniform.Catalog.small_price hl ht hm small hx hy ha ha' hb upper on₀ hp
      (weight_nn72 h) (weight_ceiling hu) hs ch agree he0 lif law graph light (weight_rate h).le
  by_cases hor : Wide.Orthogonal F H
  · exact Wide.Catalog.Lane.price hor Wide.Catalog.schedule hl hl0 ht (by omega) hm (by omega)
      hx hy ha ha' hb upper on₀ hp (weight_nn72 h) (weight_ceiling hu)
      hs ch agree he0 lif law graph light (weight_rate h).le
  have narrow := Wide.Catalog.small_price hor hl ht hx hy ha' (by omega) on₀ hs ch agree he law graph light
  refine lt_of_lt_of_le narrow (Nat.mul_le_mul_right _ ?_)
  unfold Catalog.charge
  split_ifs <;> omega

end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}

def remain (price : ℚ) (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (Γ : Finset K) (cut : K → Ideal R) (count : ℚ) : Prop :=
  ((keepOnly N C i Γ cut).card:ℚ) ≤ count*scale + (jobs N C i Γ cut + price*scale)

variable {ls : List Bin} {limit : ℕ}
theorem Assignment.balance (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card)
    {count price : ℚ} (short : remain price N C i Γ cut count)
    (hp : price ≤ (mkFrame M e i j).fixedCharge) :
    (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (mkFrame M e i j).bill ∨
      (TagShadow N C (gateTime j) (304/100) ∧
        (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + Auction.wide (mkFrame M e i j)) := by
  let d := mkFrame M e i j
  have h₁ := sel.lines s.survey hs u hh
  have h₂ := sel.surfaces s hs ok u hh hn
  have summary (r : ℚ) (hr : d.trim ≤ r) (ht : TagShadow N C (gateTime j) (304/100) → ceilingFee d ≤ r) :
      (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (d.bill - d.trim + r) := by
    have charge := cost_bound s hs ok sel u hh hn r hr ht
    have cover := sel.cover i
    change _ ≤ paid d+r at charge
    rw [div_le_iff₀ Frame.scale_pos] at charge ⊢
    rw [add_mul,add_mul]
    unfold remain at short
    unfold paid at charge
    unfold Frame.bill
    change _ ≤ (spill Γ cut (e/1000) + d.irregular)*scale at h₂
    have hx : price*scale ≤ d.fixedCharge*scale := mul_le_mul_of_nonneg_right hp Frame.scale_pos.le
    linarith only [charge,short,cover,h₁,h₂,hx]
  by_cases h₀ : TagShadow N C (gateTime j) (304/100)
  · exact Or.inr ⟨h₀,summary _ (le_max_left _ _) (fun _ => le_rfl)⟩
  have hl := summary d.trim le_rfl (fun ht => (h₀ ht).elim)
  rw [sub_add_cancel] at hl
  exact Or.inl hl

structure Report (N : Net Ω (Fin 5)) (C e k : ℕ) (i j : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  sub : kept ⊆ keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  debit : remain (940/1000) N C i Γ cut (∑ P ∈ sponsors N C i kept cut, (registerRow N C i (e/1000) kept cut pick P).N)
  grid : ∀ a ∈ (fees k i).lots, GridBound (sponsors N C i kept cut) (registerRow N C i (e/1000) kept cut pick) a
  quotes : ∀ P ∈ sponsors N C i kept cut, ∃ x : Quote,
    x.Applies (registerRow N C i (e/1000) kept cut pick P) ∧ 10000000000000000 ≤ x.score (fees k i)
  trim : TagShadow N C (gateTime j) (304/100) → ∀ a ∈ (fees k i).lots,
    a.Trim (group k i) (sponsors N C i kept cut) (registerRow N C i (e/1000) kept cut pick)

theorem Report.bound (r : Report N C e k i j Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f (lane k) i j)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : check k M e = true)
    (hk : k ≤ 4) (hw : testWindow k M e = true)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card) : False := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have reg : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,r.sub.trans keep.sub,fun z hz => keep.ok z (r.sub hz)⟩
  have hv := verified k hk i s.located.row
  have cover : (fees k i).Covers (sponsors N C i r.kept cut) (registerRow N C i (e/1000) r.kept cut r.pick) := by
    constructor
    · intro b hb
      obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := r.grid b hb
      exact Lot.of_grid hg hm hc
    intro b hb
    obtain ⟨x,hx,hc⟩ := r.quotes b hb
    exact Quote.charge hx hv hc
  obtain ⟨hx,hq⟩ := reg.net_credit s
  rw [←reg.credit_total _ r.pick] at hq
  apply hn.le.not_gt
  apply weighted hk s.located.row s.located.chosen s.located.adjacent hs hw cover hx hq.le
  rcases sel.balance s hs ok u hh hn r.debit
    (by unfold Frame.fixedCharge; split <;> norm_num) with h|⟨tag,h⟩
  · exact Or.inl h
  exact Or.inr ⟨h,r.trim tag⟩
end Iris71.Certificate.Corridor.Section
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

variable {g f : Decoders} {w : K} {t : Finset K} {r : I → K}
variable {B V : Polynomial K} {a h m : ℕ}

def Reported72 : Prop :=
  ∀ {g w t h m N rows i j}, Scene g w t h m N rows i j →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    Nonempty (Report N ((panel h m).cost h*1000) (panel h m).slope (band h m) i j t cut)

theorem exclude_reported_at (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (hl : 1004 ≤ h) (hu : h ≤ 5516) (he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h)
    (hm : m ≤ h) (pr : Catalog.Price5 g w t h m ∧ CommonLift g w t h m) : False := by
  have hd := passage_at (by omega) hu c agree he hm pr.2
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,hu,hm,pr,hw,hz⟩
  obtain ⟨cut,sel⟩ := scene.assignment
  obtain ⟨ledger⟩ := hcol scene cut sel
  exact ledger.bound sel hw hf (certified h m) hk (adjusted h m (by omega)) scene.data ⟨by omega,hu⟩ hn

/-- The part of the upper interval left after the four non-peak panels.
The same index supplies both price bounds and the mixed layer estimate. -/
def Peak7114 : Prop :=
  ∃ (g : Decoders) (w : K) (t : Finset K) (h m : ℕ),
    Iris71.Geo.Ruling.Tuned.Agreement g w t h ∧ 264940000000000000 = t.card ∧
    1031 ≤ h ∧ h ≤ 1165 ∧ 719 ≤ m ∧ m ≤ h ∧
    Catalog.Tight5 g w t h m ∧ Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m ∧
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) ∧
    (∃ c : ℕ, View.PeakPicked g w t c)

def Corner7116 : Prop :=
  ∃ (g : Decoders) (w : K) (t : Finset K) (h m : ℕ),
    Iris71.Geo.Ruling.Tuned.Agreement g w t h ∧ 264940000000000000 = t.card ∧
    1031 ≤ h ∧ h ≤ 1042 ∧ h - 35 ≤ m ∧ m ≤ h ∧
    Catalog.Tight5 g w t h m ∧ Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m ∧
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C)

theorem reduce_peak (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (lo : a + 1031 ≤ B.natDegree) (liftable : 1031 ≤ B.natDegree+a) (hi : B.natDegree ≤ a + 5516) :
    Peak7114 ∨ Corner7116 := by
  let h := max 1031 (B.natDegree-a)
  have strongBase : 1031 ≤ h := by unfold h; omega
  have base : 1024 ≤ h := by unfold h; omega
  have hl : 1004 ≤ h := by unfold h; omega
  have hu : h ≤ 5516 := by unfold h; omega
  have he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h := by unfold h; omega
  have he24 : (a+1024 ≤ B.natDegree ∧ 1024 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h := by unfold h; omega
  by_cases clear : 1166 ≤ h
  · obtain ⟨m,hm,h5,h6,lift⟩ := joint_prices clear hu c agree he
    exact (exclude_reported_at hcol c hn agree hl hu he hm ⟨h5.relax,.inl clear,lift⟩).elim
  have ht : h ≤ 1165 := by omega
  obtain ⟨m,hm,h5,h6,lift⟩ := Iris71.Geo.Radial.Quintic.joint_peak ht base hu c agree he24
  by_cases small : m < 719
  · exact (exclude_reported_at hcol c hn agree hl hu he hm
      ⟨h5.relax,.inr ⟨base,small⟩,fun C τ ha hb hc => lift C τ ha hb (by omega)⟩).elim
  have hs : 0 ≤ m := Nat.zero_le m
  by_cases hi1043 : 1043 ≤ h
  · have ok : peak7114.matches h m := by simp [Panel.matches,peak7114]; omega
    obtain ⟨nh,U,u⟩ := Panel.obtain_layer peak_valid ok hm c agree he
      (fun C τ ha hb hc => lift C τ (by omega) hb (by omega))
    have view : View peak7114 h m nh := ⟨peak_valid,ok,Donor.hi u⟩
    exact Or.inl ⟨g,w,t,h,m,⟨r,B,V,f,a,c,agree,he⟩,hn,strongBase,ht,by omega,hm,h5,h6 (by omega) hs,lift,
      ⟨peak7114.cost h, view.selectPeak u⟩⟩
  by_cases shift12 : 36 + m ≤ h
  · have ok : peakShift16.matches h m := by simp [Panel.matches,peakShift16]; omega
    obtain ⟨nh,U,u⟩ := Panel.obtain_layer peak_shift_valid ok hm c agree he
      (fun C τ ha hb hc => lift C τ (by omega) hb (by omega))
    have view : View peakShift16 h m nh := ⟨peak_shift_valid,ok,Donor.hi u⟩
    exact Or.inl ⟨g,w,t,h,m,⟨r,B,V,f,a,c,agree,he⟩,hn,strongBase,ht,by omega,hm,h5,h6 (by omega) hs,lift,
      ⟨peakShift16.cost h, view.selectPeakShift16 u⟩⟩
  exact Or.inr ⟨g,w,t,h,m,⟨r,B,V,f,a,c,agree,he⟩,hn,strongBase,by omega,by omega,hm,h5,h6 (by omega) hs,lift⟩

theorem exclude_reported (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (lo : a + 1166 ≤ B.natDegree) (hi : B.natDegree ≤ a + 5516) : False := by
  let h := B.natDegree-a
  have hl : 1166 ≤ h := by unfold h;omega
  have hu : h ≤ 5516 := by unfold h;omega
  have he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h := by unfold h;omega
  obtain ⟨m,hm,pr,hd⟩ := passage hl hu c agree he
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,hu,hm,pr,hw,hz⟩
  obtain ⟨cut,sel⟩ := scene.assignment
  obtain ⟨ledger⟩ := hcol scene cut sel
  exact ledger.bound sel hw hf (certified h m) hk (adjusted h m (by omega)) scene.data ⟨by omega,hu⟩ hn
end Atlas71.Physical.Mixed.Numeric
end
end
end UnitRevisedClosing

section UnitRevisedPlan
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 21500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction
open scoped Classical
variable {N : Net Ω (Fin 5)} {C M G h k e f : ℕ} {i j : Bin} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {pick : Ideal R → Dual.Family}

structure Allocation (N : Net Ω (Fin 5)) (C : ℕ) {M h e k : ℕ} (plan : Pricing h M e k)
    (L : Layers (value M)) (i j : Bin) (g : Decoders) (w : K) (Γ : Finset K) (cut : K → Ideal R) where
  remaining : Finset K
  full : remaining = keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  active : ActiveDirections plan.terms (sponsors N C i remaining cut)
    (registerRow N C i (e/1000) remaining cut pick)
  prices : ∀ P ∈ sponsors N C i remaining cut,
    (venue k i).Assessed (registerRow N C i (e/1000) remaining cut pick P)
  moments : FourSources plan.terms N C L i (sponsors N C i remaining cut)
      (registerRow N C i (e/1000) remaining cut pick) →
    ∀ a ∈ (fees k i).lots, WindowRows.serves k i a.slot = false → GridBound (sponsors N C i remaining cut) (registerRow N C i (e/1000) remaining cut pick) a

theorem Allocation.report {plan : Pricing h M e k}
    (alloc : Allocation N C plan L i j g w Γ cut)
    (sel : Assignment N C (gateTime j) g w Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f (Settlement.lane k) i j)
    (hs : (Settlement.mkFrame M e i j).safe (Settlement.price k i))
    (hk : k ≤ 4) (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) :
    Nonempty (Report N C e k i j Γ cut) := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have sub : alloc.remaining ⊆ keepOnly N C i Γ cut := alloc.full.subset
  have q : Regular N C i j g w Γ alloc.remaining cut :=
    ⟨sel,ht,sub.trans keep.sub,fun z hz => keep.ok z (sub hz)⟩
  obtain ⟨d,hc,hd⟩ := plan.bound
  have inv := q.invoices u hn hh hc _ plan.limit hd (e/1000) alloc.pick
  have reg := q.register (e/1000) alloc.pick s.located.gap
  have src := reg.sources s.survey s.located
    (show Screening plan.terms _ _ from ⟨inv,alloc.active.base,alloc.active.projected⟩)
    (baseProjection.rebate_free (by rw [plan.weakGOne];norm_num))
    (firstProjection.lens.rebate_free (by rw [plan.weakHOne];norm_num))
  have paid := quoted_at hk s.located.row
  have paidCount := q.net_total s plan.limits hs.2.1 alloc.pick
  have debit : remain (940/1000) N C i Γ cut
      (∑ P ∈ sponsors N C i alloc.remaining cut, (registerRow N C i (e/1000) alloc.remaining cut alloc.pick P).N) := by
    unfold remain jobs
    rw [alloc.full] at paidCount ⊢
    exact paidCount
  refine ⟨⟨alloc.remaining,sub,alloc.pick,debit,?_,
    q.quotes s alloc.pick (venue k i) paid.verified paid.ceiling paid.sheet (fun _ hP => (alloc.prices _ hP).classified),?_⟩⟩
  · intro a ha
    by_cases he : WindowRows.serves k i a.slot = true
    · exact WindowRows.receipt (plan.booked i s.located.row) s.survey s.located src reg a ha he
    exact alloc.moments src a ha (Bool.eq_false_iff.mpr he)
  exact fun tag a _ => plan.trim reg s.survey s.located src tag a
end Iris71.Certificate.Corridor.Section
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section

def Allocated72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    Nonempty (Allocation N ((panel h m).cost h*1000) (pricing72 h m s.high) rows i j g w t cut)

theorem reported (a : Allocated72) : Reported72 := by
  intro g w t h m N rows i j s cut sel
  obtain ⟨r⟩ := a s cut sel
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band; split_ifs <;> decide
  exact r.report sel s.sel s.safe hk s.data ⟨by have := s.low;omega,s.high⟩ s.count
end Atlas71.Physical.Mixed.Numeric
end
end
end UnitRevisedPlan

section UnitRevisedAward
set_option autoImplicit false
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def AllRows (k M : ℕ) :=
  ∀ i ∈ Settlement.lane k, (book72 k i).Complete k M i

structure Pressure72 : Prop where
  first : AllRows 0 11912438
  second : AllRows 1 12176043
  third : AllRows 2 12559854
  fourth : AllRows 3 12096628
  last : AllRows 4 13706000

theorem Pressure72.applies (u : Pressure72) (h m : ℕ) :
    AllRows (band h m) (panel h m).mass := by
  unfold Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs
  · exact u.first
  · exact u.second
  · exact u.third
  · exact u.fourth
  exact u.last

def Prices72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut, (venue (band h m) i).Assessed (postedRow N C i plan.terms Δ cut P)

theorem assembled (u : Pressure72) (p : Prices72) : Allocated72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  let pick := choose N C i plan.terms Δ cut
  refine ⟨⟨Δ,rfl,pick,postings_active N C i plan.terms Δ cut,p s cut sel,?_⟩⟩
  intro src a ha hs
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have loc := s.sel.located
  have reg := q.register ((panel h m).slope/1000) pick loc.gap
  exact (u.applies h m i loc.row).receipt (plan.ordered i loc.row) plan.limits loc.row
    s.sel.survey loc src reg a ha hs
end Atlas71.Physical.Mixed.Numeric
end
end
end UnitRevisedAward

section UnitRevisedField
set_option autoImplicit false
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
theorem audited {k : ℕ} {i : Bin} (hk : k ≤ 4) (hi : i ∈ Settlement.lane k) :
    Surveyed (venue k i) := by
  interval_cases k
  · exact survey0 i hi
  · exact survey1 i hi
  · exact survey2 i hi
  · exact survey3 i hi
  exact survey4 i hi
end Iris71.Certificate.Corridor.Auction
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Field72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      0 < r.N → Witness (venue (band h m) i) r

theorem prices72 (f : Field72) : Prices72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hs := quoted_at hk s.sel.located.row
  have hc := audited hk s.sel.located.row
  intro _ _ _ P hp
  exact q.spot (D:=plan.terms) s.sel s.count hs.stop hs.ceiling hc.1 hc.2.1 hc.2.2 hp (f s cut sel P hp)
end Atlas71.Physical.Mixed.Numeric
end
end
end UnitRevisedField

section UnitRevisedAccord

-- Source module RevisedAccord
section
set_option autoImplicit false
section
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000
namespace Iris71.Certificate.Corridor.Auction
def Enables (p : QuotePanel) (slope cap : ℕ) : Prop :=
  Qualified p ((slope:ℚ)/1000) cap ∧ Lines.Ready p.sheet.law ((slope:ℚ)/1000)
theorem morePanels {k slope cap : ℕ} {l : List Bin} {i : Bin}
    (h : Enables (venue k i) slope cap)
    (next : ∀ j ∈ l, Enables (venue k j) slope cap) :
    ∀ j ∈ i::l, Enables (venue k j) slope cap := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact h
  exact next j u
theorem enablesBand0 : ∀ i ∈ Settlement.lane 0, Enables (venue 0 i) 15959 1165 :=
  by simp [Settlement.lane]
theorem enablesBand1 : ∀ i ∈ Settlement.lane 1, Enables (venue 1 i) 16374 1165 :=
  by simp [Settlement.lane]

theorem enables96 : Enables panel96 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables19 : Enables panel19 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables45 : Enables panel45 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables71 : Enables panel71 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables97 : Enables panel97 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables20 : Enables panel20 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables46 : Enables panel46 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables72 : Enables panel72 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables98 : Enables panel98 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables21 : Enables panel21 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables47 : Enables panel47 17555 1165 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand2 : ∀ i ∈ Settlement.lane 2, Enables (venue 2 i) 17555 1165 :=
  morePanels (i:=b2_0) enables96 <|
  morePanels (i:=b2_1) enables19 <|
  morePanels (i:=b2_2) enables45 <|
  morePanels (i:=b2_3) enables71 <|
  morePanels (i:=b2_4) enables97 <|
  morePanels (i:=b2_5) enables20 <|
  morePanels (i:=b2_6) enables46 <|
  morePanels (i:=b2_7) enables72 <|
  morePanels (i:=b2_8) enables98 <|
  morePanels (i:=b2_9) enables21 <|
  morePanels (i:=b2_10) enables47 <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem enables73 : Enables panel73 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables99 : Enables panel99 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables22 : Enables panel22 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables48 : Enables panel48 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables74 : Enables panel74 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables100 : Enables panel100 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables23 : Enables panel23 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables49 : Enables panel49 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables75 : Enables panel75 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables101 : Enables panel101 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables24 : Enables panel24 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables50 : Enables panel50 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enables76 : Enables panel76 16095 1626 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand3 : ∀ i ∈ Settlement.lane 3, Enables (venue 3 i) 16095 1626 :=
  morePanels (i:=b3_0) enables73 <|
  morePanels (i:=b3_1) enables99 <|
  morePanels (i:=b3_2) enables22 <|
  morePanels (i:=b3_3) enables48 <|
  morePanels (i:=b3_4) enables74 <|
  morePanels (i:=b3_5) enables100 <|
  morePanels (i:=b3_6) enables23 <|
  morePanels (i:=b3_7) enables49 <|
  morePanels (i:=b3_8) enables75 <|
  morePanels (i:=b3_9) enables101 <|
  morePanels (i:=b3_10) enables24 <|
  morePanels (i:=b3_11) enables50 <|
  morePanels (i:=b3_12) enables76 <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem enables102 : Enables panel102 10751 5516 := ⟨by decide +kernel, by decide +kernel⟩
theorem enablesBand4 : ∀ i ∈ Settlement.lane 4, Enables (venue 4 i) 10751 5516 :=
  morePanels (i:=b4_0) enables102 <|
  (by simp [Iris71.Certificate.Corridor.lane4])
end Iris71.Certificate.Corridor.Auction
end

section
set_option maxHeartbeats 3500000
set_option maxRecDepth 33000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

theorem bandService (h m : ℕ) (hi : h ≤ 5516) :
    5411000 ≤ (panel h m).mass ∧ ∃ cap, h ≤ cap ∧
      ∀ i ∈ Settlement.lane (band h m), Enables (venue (band h m) i) (panel h m).slope cap := by
  unfold Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs
  · exact ⟨by decide,1165,by omega,enablesBand0⟩
  · exact ⟨by decide,1165,by omega,enablesBand1⟩
  · exact ⟨by decide,1165,by omega,enablesBand2⟩
  · exact ⟨by decide,1626,by omega,enablesBand3⟩
  · exact ⟨by decide,5516,by omega,enablesBand4⟩
theorem Scene.service {g w t h m N rows i j} (s : Scene g w t h m N rows i j) :
    Service g w t N ((panel h m).cost h*1000) i j ((panel h m).slope/1000)
      (venue (band h m) i) := by
  obtain ⟨hm,c,hc,ready⟩ := bandService h m s.high
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hq := quoted_at hk s.sel.located.row
  have a := audited hk s.sel.located.row
  have v := ready i s.sel.located.row
  exact v.1.service (by have := s.low;omega) s.high hc s.data s.sel
    ⟨hq.ceiling,hq.sheet,hq.stop,a.1,a.2.1,a.2.2,v.2,hq.verified⟩ hm
end Atlas71.Physical.Mixed.Numeric
end
end
end
end UnitRevisedAccord

section UnitRevisedOrigin
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {D : Certificate.Interval.Terms E}

open Iris71.Dual

theorem clock_eq (t : ℚ) : t-value 215000+Lines.gap = timeL t := by
  norm_num [timeL,lastAt,value,rat,Lines.gap]
  ring

theorem Regular.loss_eq (q : Regular N C i j g w Γ Δ cut) (J : Ideal R) :
    q.children.loss J = adjustment N C i J := by
  change (if rankKid J = 1 then surfaceLoss J else
    Lines.charge J (closeTime i N C (seating N C i J)-value 215000)) = _
  rw [Lines.charge,clock_eq]
  rfl

def Regular.batch (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j) (hp : P ∈ sponsors N C i Δ cut) :
    Batch q.children g w Γ E (postedRow N C i D Δ cut P) where
  nodes := mine (kids Δ cut) (seating N C i) P
  some := fun _ hx => (mem_filter.mp hx).1
  fibre := fiber Δ cut
  subset := fun _ _ _ hz => q.sub (fiber_mem.mp hz).1
  onCurve := fun _ _ => q.toAssignment.fiber_on q.sub
  time := by
    intro J hJ
    change closeTime i N C (seating N C i J)-value 215000 = closeTime i N C P-value 215000
    rw [(mem_filter.mp hJ).2]
  count := by
    intro ht
    apply (q.family_size (D:=D) s P hp ht).trans
    apply sum_le_sum
    intro J _
    rw [Children.samples,q.loss_eq]
    exact le_rfl
  price := le_rfl
def Early (b : QuotePanel) (r : Entry) : Prop :=
  r.Q < val b.free.q*r.N → r.t < val b.stop →
    val b.sheet.law.tax.s * r.Q ≤ r.H ∧ Item b r ∧
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val (if r.family = .front then z.J else z.H) ∧ r.sJ ≤ val z.J ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C

end Iris71.Certificate.Corridor.Section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Early72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      0 < r.N → Early (venue (band h m) i) r

theorem field_of_early (f : Early72) : Field72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  intro _ _ _ P hp _ hn
  exact ⟨(q.batch (D:=plan.terms) s.sel hp).plain s.service,f s cut sel P hp hn⟩
end Atlas71.Physical.Mixed.Numeric
end
end
end UnitRevisedOrigin

section UnitRevisedControl
set_option autoImplicit false
/- AtlasFamily71 -/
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
namespace Projection
variable (p : Projection)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem W_positive : (0:ℚ) < p.W := by
  rw [p.W_expr]
  have := p.β_pos
  have := Dual.V_pos
  positivity
theorem inside (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 ≤ s) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hF : Clocked N p.π p.D (unitC C))
    (hP : Parent P axis) (ha : z+r ≤ age N C P)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b r)
    (hh : ∀ i ∈ U₀, P ≤ M i) :
    (∑ i ∈ U₀, p.payment E b r (M i) (d₀ i)) ≤ p.actual E axis P / (E*Dual.V) := by
  have hi := p.ind hP.prime hP.seeds
  have hd : dim (p.image P) = 2 := Nat.succ.inj ((p.dimension hP.prime hi).trans hP.size)
  have hz (i : ι) : baseTime z b (d₀ i) ≤ z := by unfold baseTime;split <;> linarith
  have he := hF.inside (W:=p.W) (a:=z+r) (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀)
    (z:=fun i => baseTime z b (d₀ i)) (low:=fun _ => childFloor (z+r) z s r)
    (g:=normal2 axis G C) p.W_positive (padded_good ..) (p.prime hP.prime hi) hd
    (by decide) (Fintype.card_fin _) (p.child_compare hn hp)
    (fun i h => p.site_child q hs (hp i h) (ht i h) (z+r))
    (by
      intro i h
      obtain ⟨Q,hQ⟩ := p.child_probe q (hp i h)
      exact ⟨_,Q,(p.weight_child hs (hp i h)).le,p.parent_mass q hP (hp i h) (hh i h) hQ⟩)
    (by
      intro i h j hj _
      apply (hz i).trans
      interval_cases j <;> simp [childFloor] <;> linarith)
    (by
      intro i h
      rw [p.height_eq hP.prime hi]
      exact ha) (fun i _ => (hz i).trans (by linarith))
  have hfix : (∑ i ∈ U₀, rise (z+r) (baseTime z b (d₀ i)) (childFloor (z+r) z s r)
      (p.cost E (M i) (d₀ i)) (d₀ i) 2) = ∑ i ∈ U₀, p.payment E b r (M i) (d₀ i) :=
    sum_congr rfl (fun i h => Pane.cash_eq hr (hp i h).small)
  rw [hfix,←p.weight_parent hs hP] at he
  exact (le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right (pow_pos hs.fac 2)).mp
    (le_of_mul_le_mul_right he (Pane.mass_positive hs axis))) p.W_positive)
end Projection
end Iris71.Geo
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {D : Certificate.Interval.Terms E}

open Iris71.Dual
/-- Each nonempty group of children is paid by the height of its common parent. -/
theorem Regular.control (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j)
    (hp : P ∈ sponsors N C i Δ cut) (hne : P ≠ ⊥) {price : ℚ}
    (side : price ≤ Lines.V*E) :
    price * (postedRow N C i D Δ cut P).Q ≤ (postedRow N C i D Δ cut P).H := by
  let U := mine (kids Δ cut) (seating N C i) P
  let r := closeTime i N C P-value 215000
  have he := s.survey.scale.large
  have hu := (q.sponsor hp hne).1
  have ht (a : Ideal R) (ha : a ∈ U) : q.children.hours a = r := by
    change closeTime i N C (seating N C i a)-value 215000 = _
    rw [(mem_filter.mp ha).2]
  have hval (a : Ideal R) (ha : a ∈ U) : Child a (rankKid a) :=
    q.children.valid a (mem_filter.mp ha).1
  have hz : 0 ≤ r := by
    apply sub_nonneg.mpr
    rw [closeTime,ite_eq_right hne]
    exact le_max_left ..
  have hQ : (postedRow N C i D Δ cut P).Q =
      ∑ a ∈ U, firstProjection.payment E (value 170000) r a (rankKid a) := by
    apply sum_congr rfl
    intro a ha
    change firstProjection.payment E _ (q.children.hours a) a _ = _
    rw [ht a ha]
  have hH : (postedRow N C i D Δ cut P).H = firstProjection.actual E (isAxis P) P :=
    ite_eq_right hne
  rw [hQ,hH]
  rcases U.eq_empty_or_nonempty with ho|⟨a,ha⟩
  · rw [ho,sum_empty,mul_zero]
    exact firstProjection.actual_nn he hu
  have high : value 215000 + r ≤ age N C P := by
    have hx := q.kid (mem_filter.mp ha).1
    have hh := (seated N C i a).low q.time hx.1 hx.2.2.1
    rw [(mem_filter.mp ha).2,closeTime,ite_eq_right hne] at hh
    have h : value 215000 < value 900000 := by norm_num [value,rat]
    have hv := (lt_max_iff.mp hh).resolve_left h.not_gt
    unfold r
    rw [closeTime,ite_eq_right hne,max_eq_right (h.trans hv).le,add_sub_cancel]
  have hfee := firstProjection.inside (z:=value 215000) (s:=value j.gap)
    (b:=value 170000) (r:=r) (d₀:=rankKid) (M:=id) (U₀:=U) s.survey.weights s.survey.scale
    (val_nn _) (val_nn _) hz s.survey.left.clock hu high
    (fun u h v h' => q.children.separate u (mem_filter.mp h).1 v (mem_filter.mp h').1)
    hval (fun u h => by rw [←ht u h];exact q.children.later u (mem_filter.mp h).1)
    (fun u h => by rw [← (mem_filter.mp h).2];exact (seated N C i u).cover)
  have nn : 0 ≤ ∑ a ∈ U, firstProjection.payment E (value 170000) r a (rankKid a) :=
    sum_nonneg fun t ht => firstProjection.pay_nn he (val_nn _) hz (hval t ht)
  apply le_trans (mul_le_mul_of_nonneg_right side nn)
  change Dual.V*E*_ ≤ _
  rw [mul_comm Dual.V,mul_comm]
  exact (le_div_iff₀ (mul_pos he Dual.V_pos)).mp hfee

def PricedEarly (b : QuotePanel) (r : Entry) : Prop :=
  r.Q < val b.free.q*r.N → r.t < val b.stop →
    Item b r ∧
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val (if r.family = .front then z.J else z.H) ∧ r.sJ ≤ val z.J ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C

end Iris71.Certificate.Corridor.Section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Parents72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → 0 < r.N → PricedEarly (venue (band h m) i) r

theorem early_of_parents (f : Parents72) : Early72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  intro _ _ _ P hp _ hn cost stop
  obtain ⟨_,_,_,ready⟩ := bandService h m s.high
  have hside := (Sheets.frame (ready i s.sel.located.row).1.1).side
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have hstop := (quoted_at hk s.sel.located.row).stop
  have hne : P ≠ ⊥ := by
    intro he
    change closeTime i N C P < value (venue (band h m) i).stop at stop
    rw [closeTime,if_pos he,hstop] at stop
    exact (lt_irrefl _ stop)
  exact ⟨q.control (D:=plan.terms) s.sel hp hne hside,f s cut sel P hp hne hn cost stop⟩
end Atlas71.Physical.Mixed.Numeric
end
end
end UnitRevisedControl

section UnitRevisedDeal
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A P : Ideal R} {E : ℚ} {D : Certificate.Interval.Terms E}

open Iris71.Dual
variable {b : QuotePanel} {r : Entry} {v : Family}

/-- These are the local data that do not depend on the choice of family. -/
structure Measured (b : QuotePanel) (r : Entry) : Prop where
  start : val 215000 ≤ r.t
  stop : r.t ≤ val b.stop
  count : 0 ≤ r.N
  ceiling : r.N ≤ 265
  debit : 0 ≤ r.Q
  pay : r.Q ≤ rat 200 b.sheet.law.hi
  degree : 0 ≤ r.G
  height : 0 ≤ r.H
  other : 0 ≤ r.J
  low : r.G/2 ≤ r.H
  half : r.G/2 ≤ r.J
  plain : b.sheet.law.Paid r (fun _ => 0)

/-- Small groups need no single-parent motion estimate. -/
theorem Measured.minor (h : Measured b r) (a : b.well = true)
    (side : val b.sheet.law.tax.s * r.Q ≤ r.H) {kind : ℕ}
    (hk : kind = 1 ∨ kind = 2) (h₁ : kind = 1 → r.N ≤ val 6000000*r.H)
    (h₂ : kind = 2 → r.N ≤ val 3030000*r.J) :
    b.Assessed r := by
  have mem : kind ∈ kinds := by rcases hk with rfl|rfl <;> decide
  have hu : kind ≤ 3 := by omega
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a mem
  obtain ⟨h₀,ht,_,hc⟩ := QuotePanel.setup a
  refine Or.inr ⟨s,hs,fun _ => True,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg Dual.val h₀).le.trans h.start,
      h.stop.trans (congrArg Dual.val ht).ge,trivial,fun l => by omega,fun l => by omega⟩
  · intro i hi;omega
  · intro t _ ht;omega
  · intro t _ ht;omega
  · exact fun _ u => ⟨h.count,h.ceiling,u.after,h.pay,side,h.degree,h.height,h.other,h.half⟩
  intro t v y hw _
  simp only [Evaluated,if_pos hu]
  refine ⟨h.plain.local (w:=b.sheet.window t) hc h.count h.debit hw.before (fun _ => val_zero.le),
    ?_,fun hj => inverse_charge h.other (h₂ hj),?_⟩
  · intro hj
    exact inverse_charge h.height ((h₁ hj).trans
      (mul_le_mul_of_nonneg_right (val_le.mpr (le_max_left ..)) h.height))
  intro hx hy;omega

def CapsAt (b : QuotePanel) (r : Entry) : Prop :=
    ∀ j ≤ b.sheet.n, r.t ≤ val (b.sheet.tick j) →
      let z := b.sheet.row j
      r.sG ≤ val z.G ∧ r.sH ≤ val (if r.family = .front then z.J else z.H) ∧ r.sJ ≤ val z.J ∧ r.g ≤ val z.g ∧
      r.h ≤ val z.h ∧ r.H ≤ val z.C ∧ r.J ≤ val z.C


def AdmitGrade (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Entry) : Prop :=
  (r.g ≠ 0 → baseProjection.Screen D.g P ∧ D.g.f*r.g ≤ r.N) ∧
  (r.h ≠ 0 → firstProjection.lens.Screen D.h P ∧ D.h.f*r.h ≤ r.N)
def WithGrade (r : Entry) (v : Family) := {r with family := v}

def OpenGroup (b : QuotePanel) (r : Entry) : Prop :=
  r.Q < val b.free.q*r.N ∧ r.t < val b.stop ∧
  val 6000000*r.H < r.N ∧ val 3030000*r.J < r.N

def Offer (b : QuotePanel) (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Entry) :=
  ∃ v : Family, let y := WithGrade r v
    (y.family.useG → baseProjection.Screen D.g P) ∧
    (y.family.useH → firstProjection.lens.Screen D.h P) ∧
    Item b y ∧ CapsAt b y

theorem Measured.deal (h : Measured b r) (a : b.well = true)
    (l : Auction.Licensed b.sheet.book) (i : b.indexed = true)
    (side : r.t < val b.stop → val b.sheet.law.tax.s * r.Q ≤ r.H)
    (fg : D.g.f = 3/100) (fh : D.h.f = 303/10000)
    (handle : OpenGroup b r → Offer b D P r) :
    ∃ v : Family, AdmitGrade D P (WithGrade r v) ∧ b.Assessed (WithGrade r v) := by
  have base : AdmitGrade D P (WithGrade r .base) := by
    simp [AdmitGrade,WithGrade,Entry.g,Entry.h,Family.useG,Family.useH]
  have free (hh : val b.free.q*r.N ≤ r.Q) :
      b.Assessed (WithGrade r .base) :=
    Or.inl ⟨h.count,h.ceiling,h.stop,hh,(show 0 ≤ (0:ℚ) from le_rfl),le_rfl,h.height,h.other⟩
  rcases le_or_gt (val b.free.q*r.N) r.Q with cost|cost
  · exact ⟨.base,base,free cost⟩
  rcases h.stop.eq_or_lt with he|he
  · let z : Span := ⟨b.stop,b.stop,0,0,0,0,0,0⟩
    obtain ⟨_,_,hu,hc⟩ := QuotePanel.setup a
    have hv := h.plain.local (w:=z) (q:=0) hc h.count h.debit he.ge (fun _ => val_zero.le)
    rw [show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
    refine ⟨.base,base,free ?_⟩
    simp only [QuotePanel.free]
    exact hv
  have hm (v : Family) : Measured b (WithGrade r v) :=
    ⟨h.start,h.stop,h.count,h.ceiling,h.debit,h.pay,h.degree,h.height,h.other,h.low,h.half,h.plain⟩
  rcases le_or_gt r.N (val 6000000*r.H) with hf|hf
  · exact ⟨.base,base,(hm .base).minor a (side he) (kind:=1) (.inl rfl)
      (fun _ => hf) (by intro;omega)⟩
  rcases le_or_gt r.N (val 3030000*r.J) with hb|hb
  · exact ⟨.base,base,(hm .base).minor a (side he) (kind:=2) (.inr rfl)
      (by intro;omega) (fun _ => hb)⟩
  obtain ⟨v,hg,hh,it,caps⟩ := handle ⟨cost,he,hf,hb⟩
  refine ⟨v,⟨?_,?_⟩,it.assessed ⟨h.start,h.stop,h.count,h.ceiling,h.debit,h.pay,side he,
    h.degree,h.height,h.other,h.low,h.half,h.plain,caps⟩ a l i⟩
  · unfold Entry.g
    split
    · next h₀ =>
        intro _
        refine ⟨hg h₀,?_⟩
        rw [fg]
        change 3/100*r.G ≤ r.N
        norm_num [Dual.val,Dual.unit,rat] at hf
        linarith only [hf,h.low]
    exact fun h₀ => (h₀ rfl).elim
  unfold Entry.h
  split
  · next h₀ =>
      intro _
      refine ⟨hh h₀,?_⟩
      rw [fh]
      change 303/10000*r.H ≤ r.N
      norm_num [Dual.val,Dual.unit,rat] at hf
      linarith only [hf,h.height]
  exact fun h₀ => (h₀ rfl).elim

end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedDeal

section UnitRevisedPool
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A : Ideal R} {E : ℚ}

open Iris71.Dual
variable {b : QuotePanel} {r : Entry} {D : Certificate.Interval.Terms E} {P : Ideal R}

theorem Regular.measured (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j)
    (hn : 264940000000000000 = Γ.card) (hb : b.stop = i.stop)
    (hi : b.sheet.law.hi = i.hi) (hp : P ∈ sponsors N C i Δ cut)
    (srv : Service g w Γ N C i j E b) :
    Measured b (postedRow N C i D Δ cut P) := by
  let pick := choose N C i D Δ cut
  let row := postedRow N C i D Δ cut
  have he := s.survey.scale.large
  have reg := q.register E pick s.located.gap
  have hq (A : Ideal R) (_ : A ∈ sponsors N C i Δ cut) : 0 ≤ (row A).Q := by
    apply sum_nonneg
    intro a ha
    have ha' : a ∈ q.children.nodes := (mem_filter.mp ha).1
    exact firstProjection.pay_nn he (rat_nonneg _ _) (q.children.nonneg a ha') (q.children.valid a ha')
  have degree : 0 ≤ (row P).G ∧ (row P).G/2 ≤ (row P).H ∧ (row P).G/2 ≤ (row P).J := by
    by_cases h : P = ⊥
    · simp [row,postedRow,registerRow,h]
    have u := reg.parent P hp h
    simp only [row,postedRow,registerRow,ite_eq_right h]
    exact ⟨mul_nonneg (mult_pos he _).le (degreeG_nn u),first_half P _ he u,second_half P _ he u⟩
  have nh : 0 ≤ (row P).G/2 := div_nonneg degree.1 (by norm_num)
  refine ⟨reg.time P hp,?_,reg.samples P hp,?_,hq P hp,?_,degree.1,nh.trans degree.2.1,
    nh.trans degree.2.2,degree.2.1,degree.2.2,(q.batch (D:=D) s hp).plain srv⟩
  · rw [hb]; exact reg.stop P hp
  · refine (netSamples_le _ _).trans ?_
    have hc : (fiber Δ (home N C i cut) P).card ≤ 264940000000000000 :=
      (card_le_card (show fiber Δ (home N C i cut) P ⊆ Γ from
        fun z hz => q.sub (fiber_mem.mp hz).1)).trans_eq hn.symm
    have hc' := (Nat.cast_le (α:=ℚ)).mpr hc
    exact (div_le_div_of_nonneg_right hc' Frame.scale_pos.le).trans (by norm_num [Settlement.scale])
  rw [hi]
  exact (single_le_sum hq hp).trans ((q.credit_total E pick).le.trans (max_lt_iff.mp (q.children.both s)).1.le)

theorem Regular.negotiate (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (lane k) i j)
    (hn : 264940000000000000 = Γ.card) (hb : b.stop = i.stop)
    (hi : b.sheet.law.hi = i.hi) (ok : b.well = true) (hl : Auction.Licensed b.sheet.book)
    (ha : b.indexed = true) (srv : Service g w Γ N C i j E b)
    (side : val b.sheet.law.tax.s ≤ Lines.V*E) (fg : D.g.f = 3/100) (fh : D.h.f = 303/10000)
    (handle : ∀ P ∈ sponsors N C i Δ cut, P ≠ ⊥ →
      OpenGroup b (postedRow N C i D Δ cut P) → Offer b D P (postedRow N C i D Δ cut P)) :
    ∃ pick : Ideal R → Family, let row := registerRow N C i E Δ cut pick
      ActiveDirections D (sponsors N C i Δ cut) row ∧
      ∀ P ∈ sponsors N C i Δ cut, b.Assessed (row P) := by
  let row := postedRow N C i D Δ cut
  have each (P : Ideal R) : ∃ v : Family, P ∈ sponsors N C i Δ cut →
      let y := registerRow N C i E Δ cut (fun _ => v) P
      AdmitGrade D P y ∧ b.Assessed y := by
    by_cases hp : P ∈ sponsors N C i Δ cut
    · have meas := q.measured (D:=D) s hn hb hi hp srv
      have real : (row P).t < val b.stop → P ≠ ⊥ := by
        intro h he
        change closeTime i N C P < value b.stop at h
        rw [closeTime,if_pos he,hb] at h
        exact (lt_irrefl _ h).elim
      obtain ⟨v,hy⟩ := meas.deal (D:=D) (P:=P) ok hl ha
        (fun h => q.control (D:=D) s hp (real h) side) fg fh
        (fun o => handle P hp (real o.2.1) o)
      refine ⟨if P = ⊥ then .base else v,fun _ => ?_⟩
      by_cases he : P = ⊥
      · have last : (row P).t = val b.stop := by
          change closeTime i N C P = value b.stop
          rw [closeTime,if_pos he,hb]
        obtain ⟨_,_,hu,hc⟩ := QuotePanel.setup ok
        let z : Span := ⟨b.stop,b.stop,0,0,0,0,0,0⟩
        have hv := meas.plain.local (w:=z) (q:=0) hc meas.count meas.debit last.ge (fun _ => val_zero.le)
        rw [show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
        have equ : registerRow N C i E Δ cut (fun _ => if P = ⊥ then .base else v) P =
            WithGrade (row P) .base := by simp [row,registerRow,WithGrade,he,postedRow]
        dsimp only
        rw [equ]
        refine ⟨by simp [AdmitGrade,WithGrade,Entry.g,Entry.h,Family.useG,Family.useH],
          Or.inl ⟨meas.count,meas.ceiling,meas.stop,?_,le_rfl,le_rfl,meas.height,meas.other⟩⟩
        simp only [QuotePanel.free,WithGrade]
        exact hv
      have equ : registerRow N C i E Δ cut (fun _ => if P = ⊥ then .base else v) P =
          WithGrade (row P) v := by simp only [row,registerRow,WithGrade,ite_eq_right he,postedRow]
      dsimp only
      rw [equ]
      exact hy
    exact ⟨.base,fun h => (hp h).elim⟩
  choose pick spec using each
  exact ⟨pick,⟨fun P hp => (spec P hp).1.1,fun P hp => (spec P hp).1.2⟩,fun P hp => (spec P hp).2⟩
end Iris71.Certificate.Corridor.Section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Groups72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → OpenGroup (venue (band h m) i) r → Offer (venue (band h m) i) plan.terms P r

theorem fee_ratios (h m : ℕ) (hi : h ≤ 5516) :
    (pricing72 h m hi).terms.g.f = 3/100 ∧ (pricing72 h m hi).terms.h.f = 303/10000 := by
  exact (pricing72 h m hi).ratios

theorem group_allocated (f : Groups72) : Allocated72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  obtain ⟨_,_,_,ready⟩ := bandService h m s.high
  have hside := (Sheets.frame (ready i s.sel.located.row).1.1).side
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have bill := quoted_at hk s.sel.located.row
  have ok := audited hk s.sel.located.row
  have rates := fee_ratios h m s.high
  obtain ⟨pick,active,paid⟩ := q.negotiate (D:=plan.terms) s.sel s.count bill.stop bill.ceiling
    ok.1 ok.2.1 ok.2.2 s.service hside rates.1 rates.2 (f s cut sel)
  refine ⟨⟨Δ,rfl,pick,active,paid,?_⟩⟩
  intro src a ha hs
  have loc := s.sel.located
  have reg := q.register ((panel h m).slope/1000) pick loc.gap
  exact (plan.stamped i loc.row).receipt (plan.ordered i loc.row) plan.limits loc.row
    s.sel.survey loc src reg a ha hs
end Atlas71.Physical.Mixed.Numeric
end
end
end UnitRevisedPool

-- === Weak.Site / Weak.ZSite from #995 RevisedGates ===
section UnitRevisedGatesWeak

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71.Multi Iris71.Dual
theorem first_new (F : R) : firstProjection.rate F =
    3/4*intrinsic F + planeB F*88024/(4*276800) := by
  rw [Projection.rate,seed_wt]
  change 3/4 * intrinsic F + (planeB F:ℚ)*88024 / (4*((276799:ℕ)+1:ℚ)) = _
  norm_num
end Iris71.Geo
end
end

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Atlas71 Atlas71.Multi Koala73.Geometry Module Submodule
open scoped Classical

private theorem second_le {U V : ℕ → ℤ} {a b : ℤ} {u : ℕ}
    (hu : ∀ m ≥ u, (U (m+1+1)-U (m+1))-(U (m+1)-U m) = a)
    (hv : ∀ m ≥ u, (V (m+1+1)-V (m+1))-(V (m+1)-V m) = b)
    (h : ∀ m, U m ≤ V m) : a ≤ b := by
  by_contra! hba
  have hstep (j : ℕ) :
      V (u+j+1) - V (u+j) + j ≤
        V (u+1) - V u - (U (u+1) - U u) + (U (u+j+1) - U (u+j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₀ := hu (u+j) (by omega)
      have h₁ := hv (u+j) (by omega)
      rw [← Nat.add_assoc]
      omega
  let t := (V (u+1) - V u - (U (u+1) - U u)).toNat+1
  have hg (k : ℕ) : V (u+t+k)-U (u+t+k)+k ≤ V (u+t)-U (u+t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hstep (t+k)
      rw [← Nat.add_assoc] at hh ⊢
      have ht : V (u+1) - V u - (U (u+1) - U u) < (t:ℤ) := by unfold t; omega
      omega
  let k := (V (u+t)-U (u+t)).toNat+1
  have hh := hg k
  have he := h (u+t+k)
  have hk : V (u+t)-U (u+t) < (k:ℤ) := by unfold k; omega
  omega

variable {K σ : Type} [Field K] [Infinite K] [Finite σ]
variable {J : Ideal (MvPolynomial σ K)} {f : MvPolynomial σ K}
variable {A B : Submodule K (MvPolynomial σ K)}

private theorem second_eq (ha : Good A) (hd : dim J ≤ 2) :
    ∃ r : ℕ, ∀ i ≥ r, ∀ j ≥ r,
      let g₀ := fun n : ℕ => col J ((standard σ K)^i * A^n)
      (g₀ (j+1+1)-g₀ (j+1))-(g₀ (j+1)-g₀ j) = symbol J [A,A] := by
  obtain ⟨r,hr⟩ := on_pair (l:=[A,A]) (I:=J) (standard_ample σ K)
    (standard_good σ K) ha (fun _ h => .inr (by simpa using h)) hd
  refine ⟨r,fun i hi j hj => ?_⟩
  simpa only [Multi.cell,moves,Multi.move,pow_succ,mul_assoc] using hr i j hi hj

theorem Clear.square (h : Clear J f A B) (hp : J.IsPrime) (hd : dim J ≤ 2)
    (hn : f ∉ J) (ha : Good A) (hb : Good B) :
    mixed J [A,A] ≤ mixed J [B,B] := by
  obtain ⟨a,h₁⟩ := second_eq ha hd
  obtain ⟨b,h₂⟩ := second_eq hb hd
  let i := a+b
  have hi : a ≤ i := Nat.le_add_right _ _
  have hj : b ≤ i := Nat.le_add_left _ _
  have hh (j : ℕ) : col J ((standard σ K)^i * A^j) ≤ col J ((standard σ K)^i * B^j) := by
    have he := (Clear.ident J ((standard σ K)^i)).mul (h.pow j)
    rw [one_mul] at he
    exact he.bound hp (by simpa using mt (hp.mem_of_pow_mem (n:=j)) hn)
      (((standard_good _ _).pow _).mul (hb.pow _))
  have ht := second_le (u:=i) (U:=fun j => col J ((standard σ K)^i * A^j))
    (V:=fun j => col J ((standard σ K)^i * B^j))
    (a:=symbol J [A,A]) (b:=symbol J [B,B])
    (fun m hm => h₁ i hi m (hi.trans hm)) (fun m hm => h₂ i hj m (hj.trans hm)) hh
  unfold mixed
  exact_mod_cast ht
end Iris71.Height

namespace Iris71.Geo.Weak
open Atlas71 Atlas71.Multi Koala73.Geometry Module Submodule Iris71.Height
open scoped Classical
variable {P : Ideal R} {D : R} {A B : System}

theorem clear_pair (hp : P.IsPrime) (hd : dim P = 3) (hi : seedIdeal P = ⊥)
    (ha : Good A) (hb : Good B) (hn : D ∉ P) (hc : Clear P D A B) :
    mixed P [A,A,S] ≤ mixed P [B,B,S] := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hs := independent_slotsS hp (seed_first hi)
  have he (A₀ : System) (hx : Good A₀) :
      mixed P [A₀,A₀,S] =
      mixed (P.map (generic slotsS Ω)) [liftSystem (Generic 1) (generic slotsS Ω) A₀,
        liftSystem (Generic 1) (generic slotsS Ω) A₀] := by
    rw [← Flow.rotate3 hd.le S_good hx hx, pane_proj directions_slotsS hp hs
      (repeat_pair hx hx) (by simp [hd])] <;> rfl
  rw [he A ha,he B hb]
  obtain ⟨hj,hc'⟩ := generic_prime slotsS hp hs
  have hJ := generic_dimension slotsS hp hs
  rw [Fintype.card_fin,hd] at hJ
  have hn' : generic slotsS Ω D ∉ P.map (generic slotsS Ω) := by
    intro hv
    apply hn
    rw [← hc']
    exact hv
  exact (hc.lift (E:=Generic 1) (generic slotsS Ω)).square hj (by omega) hn'
    (ha.change_system _ _) (hb.change_system _ _)
end Iris71.Geo.Weak
end
end

section
set_option maxHeartbeats 4800000
set_option maxRecDepth 42000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Weak
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
open Iris71.Geo.Flow Iris71.Geo.Ruling Iris71.Dual
open MvPolynomial (degreeOf pderiv degreeOf_add_le pderiv_eq_zero_of_notMem_vars mem_vars_iff_degreeOf_ne_zero)
open scoped Classical
variable {P P' : Ideal R} {F F' B : R} {H H' : Raw} {d : ℕ} {axis : Bool}
local notation "U" => axisU
local notation "B₀" => frame 1 1

private theorem graph_le (v : Graph P H) (v' : Graph P' H')
    (hb : Prime B) (hd : degreeOf 2 B = 0) (h : B ∈ P) (h' : B ∈ P') : P ≤ P' := by
  have h₁ : B ∣ includeRaw H :=
    ((hb.irreducible.dvd_iff.mp ((v.test B hd).mp h)).resolve_left
      (fun ht => v.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v.main ht))).dvd
  have h₂ : B ∣ includeRaw H' :=
    ((hb.irreducible.dvd_iff.mp ((v'.test B hd).mp h')).resolve_left
      (fun ht => v'.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v'.main ht))).dvd
  have hm : includeRaw H ∈ P' := P'.mem_of_dvd h₁ h'
  have hl : includeRaw (Flow.move H) ∈ P' := by
    have ht := v'.tangent (f:=H) hm
    rw [Motor.turn,pderiv_eq_zero_of_notMem_vars (fun h => mem_vars_iff_degreeOf_ne_zero.mp h v.free),mul_zero,sub_zero] at ht
    change includeRaw (Flow.slope H' * move H) ∈ P' at ht
    rw [map_mul] at ht
    exact (v'.prime.mem_or_mem ht).resolve_left v'.live
  have hd' : degreeOf 2 (includeRaw (Flow.slope H)) = 0 := by
    rw [raw_var,Flow.slope,two_mul]
    have hz : degreeOf 2 (pderiv 1 H) ≤ 0 := (deriv_degree _ _ _).trans v.free.le
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le hz hz))
  have hn : includeRaw (Flow.slope H) ∉ P' :=
    fun hs => v.live (P.mem_of_dvd (h₂.trans ((v'.test _ hd').mp hs)) h)
  intro f hf
  obtain ⟨n,a,b,hf'⟩ := v.eliminate hf
  have hs : f * includeRaw (Flow.slope H) ^ n ∈ P' := by
    rw [← map_pow,hf']
    exact P'.add_mem (P'.mul_mem_left _ hl) (P'.mul_mem_left _ hm)
  exact (v'.prime.mem_or_mem hs).resolve_right fun hs' => hn (v'.prime.mem_of_pow_mem n hs')

theorem graph_unique (v : Graph P H) (v' : Graph P' H')
    (hb : Prime B) (hd : degreeOf 2 B = 0) (h : B ∈ P) (h' : B ∈ P') : P = P' :=
  le_antisymm (graph_le v v' hb hd h h') (graph_le v' v hb hd h' h)
theorem graph_G (hp : Parent P axis) (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F ≤ 5) : degreeG P ≤ 297/100 := by
  have h₁ := q.invariant_price hp.prime hp.size hp.seeds
    ((v.lift.fits q.free).polar q.xy hy.ge) v.graph.law v.graph.live
  have hd := q.degree_one hp.prime hp.size ((v.lift.fits q.free).polar q.xy hy.ge) v.graph.law v.graph.live
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hx
  rw [q.exactG hp.size]
  norm_num [Plane.curveFee,Plane.fee,Plane.area,θ,hy,hd] at h₁ ⊢
  linarith only [h₁,hx']

private def box (r s a b : ℕ) := U^r * (slab 4 0 a b * B₀^2)^s
variable {r s : ℕ}
private theorem box_good (r s a b : ℕ) : Good (box r s a b) :=
  (axisU_good.pow r).mul (((slab_good 4 0 a b).mul ((frame_good 1 1).pow 2)).pow s)

private theorem box_pair (hp : Parent P axis) {C : System} (hc : Good C)
    (hr : (r:ℚ) = 59128) (hs : (s:ℚ) = 14448) (a b : ℕ) :
    Ruling.pair P (box r s a b) C =
      116920*Ruling.pair P U C + 28896*Ruling.pair P B₀ C +
        14448*b*Ruling.pair P T C := by
  have hl := repeat_pair hc S_good
  have hz := pair_seed hp hc
  unfold Ruling.pair at hz ⊢
  rw [box,mixed_mul hl hp.size.le (axisU_good.pow _) (((slab_good ..).mul ((frame_good ..).pow _)).pow _),
    mixed_pow hl hp.size.le axisU_good,
    mixed_pow hl hp.size.le ((slab_good ..).mul ((frame_good ..).pow _)),
    mixed_mul hl hp.size.le (slab_good ..) ((frame_good ..).pow _),
    mixed_pow hl hp.size.le (frame_good ..),slab_mixed hl hp.size.le (by decide : 0 ≤ 4),hz,hr,hs]
  norm_num <;> ring

private theorem box_square (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F 1) (hy : planeY F = 1) (hx : planeX F = 5)
    (hr : (r:ℚ) = 59128) (hs : (s:ℚ) = 14448) :
    Ruling.pair P (box r s (planeA F) (planeB F)) (box r s (planeA F) (planeB F)) =
      15145433856*planeB F := by
  have hu : Ruling.pair P U U = 0 := pair_zero hp (MvPolynomial.X 0)
  have ht : Ruling.pair P T T = 0 := by
    rw [pair_other hp.size T_good,seeds_right hp.prime hp.size hp.seeds]
  have hz : Ruling.pair P U B₀ = Ruling.pair P B₀ B₀ := (plane_widths hp.prime hp.size hv).1
  have hb : Ruling.pair P B₀ B₀ = 1*(planeB F:ℚ) := by simpa only [Ruling.pair,Nat.cast_one] using q.first
  have htu : Ruling.pair P T U = 1 := by
    rw [pair_other hp.size axisU_good,axisU,q.value,hy]
    norm_num
  have htv : Ruling.pair P T B₀ = 5 := by
    rw [pair_other hp.size (frame_good ..),q.total,hx]
    norm_num
  have hh := box_good r s (planeA F) (planeB F)
  rw [box_pair hp hh hr hs,pair_flip hp.size axisU_good hh,pair_flip hp.size (frame_good ..) hh,
    pair_flip hp.size T_good hh,box_pair hp axisU_good hr hs,box_pair hp (frame_good ..) hr hs,box_pair hp T_good hr hs,
    pair_flip hp.size (frame_good ..) axisU_good,pair_flip hp.size axisU_good T_good,
    pair_flip hp.size (frame_good ..) T_good,hu,ht,hz,hb,htu,htv]
  ring

theorem graph_I (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F = 5) : degreeI P ≤ 2*planeB F := by
  have u := (v.lift.fits q.free).polar q.xy hy.ge
  have hd := q.degree_one hp.prime hp.size u v.graph.law v.graph.live
  subst d
  have hr := u.resolve v.graph.law
  rw [hy,hx] at hr
  suffices h₀ : ∀ k n : ℕ, n*2 ≤ k → ((k-n*2:ℕ):ℚ) = 59128 → (n:ℚ) = 14448 →
      frame k (n*2) = «Y» → degreeI P ≤ 2*planeB F by
    exact h₀ 88024 14448 (by decide) (by norm_num) (by norm_num) rfl
  intro k n hkn hk hn hframe
  have h := (Iris71.Height.Clear.ident P (U^(k-n*2))).mul (hr.pow n)
  have hd' : 1 * includeRaw (Flow.slope H)^n ∉ P := by
    rw [one_mul]
    exact fun hz => v.graph.live (hp.prime.mem_of_pow_mem n hz)
  rw [← jet_split_gen n k hkn,hframe] at h
  have hm := clear_pair hp.prime hp.size hp.seeds jet_good
    (box_good (k-n*2) n (planeA F) (planeB F)) hd' h
  have hb := box_square hp hv q hy hx hk hn
  unfold Ruling.pair at hb
  rw [hb] at hm
  rw [degreeI]
  linarith only [hm,Nat.cast_nonneg (α:=ℚ) (planeB F)]

theorem graph_H (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F = 5) (hb : planeB F ≤ 2) :
    degreeG P / 2 + degreeI P / (4*(276800/88024)) ≤ 181/100 := by
  have h₀ : (planeB F:ℚ) ≤ 2 := by exact_mod_cast hb
  have h₁ := graph_G hp q v hy hx.le
  have h₂ := graph_I hp hv q v hy hx
  apply le_trans (add_le_add (div_le_div_of_nonneg_right h₁ (by norm_num))
    (div_le_div_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_left h₀ (by norm_num))) (by norm_num)))
  norm_num
end Iris71.Geo.Weak
end
end

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Weak
open Iris71.Geo.Flow Iris71.Geo.Ruling Atlas71 Atlas71.Multi Finset Koala73.Geometry
open MvPolynomial (degreeOf)
open scoped Classical
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {l : Lens τ ι ν} {Q : Motion} {P : Ideal R}
variable {pool : Finset (Ideal R)} {w : Ideal R → ℚ} {ax : Ideal R → Bool}

/-- A plane in the small price band must have a graph certificate. -/
def Site (l : Lens τ ι ν) (Q : Motion) (P : Ideal R) : Prop :=
  ∃ f d, PlaneLaw P f d ∧ (Q.gain*Q.Y ≤ l.magnitude f ∨
    ∃ H, InGraph P f H ∧ dim (planeIdeal P) = 3 ∧ planeX f = 5 ∧ planeY f = 1)

theorem Site.of_screen (h : ∃ f d, PlaneLaw P f d ∧ Q.gain*Q.Y ≤ l.magnitude f) :
    Site l Q P := by
  obtain ⟨f,d,p,h⟩ := h
  exact ⟨f,d,p,.inl h⟩

theorem Site.of_graph {f : R} {d : ℕ} {H : Raw} (p : PlaneLaw P f d) (v : InGraph P f H)
    (hv : dim (planeIdeal P) = 3) (hx : planeX f = 5) (hy : planeY f = 1) :
    Site l Q P := ⟨f,d,p,.inr ⟨H,v,hv,hx,hy⟩⟩

theorem rebates (ht : Q.gain*Q.Y ≤ l.coeff * topRate)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = l.bill Q.E (ax P) P ∧ Site l Q P)
    (hb : ∀ {P : Ideal R} {a : Bool} {f : R} {d : ℕ} {H : Raw}, Parent P a →
      dim (planeIdeal P) = 3 → PlaneLaw P f d → InGraph P f H →
      planeX f = 5 → planeY f = 1 → l.magnitude f < Q.gain*Q.Y →
      l.bill Q.E a P ≤ 2*Q.E*Q.V*Q.Y^2) :
    l.Rebates Q pool id w := by
  intro F prime _ _ _ hsmall _ I hI mem
  have hl := (div_lt_iff₀ Q.degree).mp hsmall
  have hfree : degreeOf 2 F = 0 := by
    by_contra hn
    have h₁ : (1:ℚ) ≤ degreeOf 2 F := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h₂ : topRate ≤ intrinsic F := (le_mul_of_one_le_right
      (show 0 ≤ topRate by norm_num [topRate]) h₁).trans (high_factor F)
    exact hl.not_ge (ht.trans ((mul_le_mul_of_nonneg_left h₂ l.positive.le).trans (l.rel F)))
  have one (P : Ideal R) (hP : P ∈ I) :
      F ∈ P ∧ (∃ H, Graph P H) ∧ w P ≤ 2*Q.E*Q.V*Q.Y^2 := by
    obtain ⟨hm,hw⟩ := mem P hP
    obtain ⟨hp,he,f,d,p,hr⟩ := hs P (hI hP) hw
    have hlow := lt_of_le_of_lt (l.dvd ((p.test F hfree).mp hm) prime.ne_zero) hl
    obtain ⟨H,v,hv,hx,hy⟩ := hr.resolve_left hlow.not_ge
    exact ⟨hm,⟨H,v.graph⟩,he.le.trans (hb hp hv p v hx hy hlow)⟩
  rcases I.eq_empty_or_nonempty with he|⟨P,hP⟩
  · rw [he,sum_empty]
    have he := zero_lt_one.trans Q.heavy
    have hv := Q.volume
    positivity
  obtain ⟨hm,⟨H,hg⟩,hu⟩ := one P hP
  rw [sum_eq_single_of_mem P hP]
  · exact hu
  intro P' hp' hne
  obtain ⟨h',⟨H',hg'⟩,_⟩ := one P' hp'
  exact (hne (graph_unique hg' hg prime hfree h' hm)).elim

private theorem multiplier_le (Q : Motion) (a : Bool) : multiplier a Q.E ≤ Q.E := by
  cases a
  · exact Q.heavy.le
  exact le_rfl

theorem rebates_g (ht : Q.gain*Q.Y ≤ topRate)
    (hy : Q.Y = weakTop) (hv : Q.V = Dual.V)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = baseProjection.bill Q.E (ax P) P ∧ Site baseProjection Q P) :
    baseProjection.Rebates Q pool id w := by
  apply rebates (ax:=ax) (by change _ ≤ 1*topRate; rwa [one_mul]) hs
  intro P a f d H hp _ q v hx hy' _
  change multiplier a Q.E*degreeG P ≤ _
  have he := zero_lt_one.trans Q.heavy
  refine (mul_le_mul (multiplier_le Q a) (graph_G hp q v hy' hx.le) (degreeG_nn hp) he.le).trans ?_
  rw [hy,hv]
  unfold weakTop Dual.V
  linarith only [he]

theorem rebates_h (ht : Q.gain*Q.Y ≤ halfTop)
    (hy : Q.Y = 3389035031273/1149396914400) (hv : Q.V = Dual.V)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = firstProjection.lens.bill Q.E (ax P) P ∧
        Site firstProjection.lens Q P) :
    firstProjection.lens.Rebates Q pool id w := by
  apply rebates (ax:=ax) (ht.trans (show halfTop ≤ 3/4*topRate by norm_num [halfTop,topRate])) hs
  intro P a f d H hp hd q v hx hy' hl
  have hb : planeB f ≤ 2 := by
    by_contra! hn
    have h₁ : (3:ℚ) ≤ planeB f := by exact_mod_cast (show 3 ≤ planeB f by omega)
    have h₂ := hl.trans_le ht
    change firstProjection.rate f < halfTop at h₂
    rw [first_new,q.intrinsic_eq,hx,hy'] at h₂
    norm_num [halfTop,Dual.V] at h₂
    linarith only [h₁,h₂]
  change multiplier a Q.E * firstProjection.H P ≤ _
  have he := zero_lt_one.trans Q.heavy
  have hh : firstProjection.H P ≤ 181/100 := by
    rw [Projection.H,show firstProjection.β = 276800/88024 by norm_num [Projection.β,firstProjection]]
    exact graph_H hp hd q v hy' hx hb
  refine (mul_le_mul_of_nonneg_left hh (mult_pos he a).le).trans ?_
  have hm := multiplier_le Q a
  rw [hy,hv]
  unfold Dual.V
  linarith only [he,hm]
end Iris71.Geo.Weak
end
end

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Weak
open Iris71.Geo.Flow Iris71.Geo.Ruling Atlas71 Atlas71.Multi Finset Koala73.Geometry
open MvPolynomial (degreeOf)
open scoped Classical
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {l : Lens τ ι ν} {Q : Motion} {P : Ideal R}
variable {pool : Finset (Ideal R)} {w : Ideal R → ℚ} {ax : Ideal R → Bool}

/-- A plane in the small price band must have a graph certificate. -/
def ZSite (l : Lens τ ι ν) (Q : Motion) (P : Ideal R) : Prop :=
  ∃ f d, PlaneLaw P f d ∧ (Q.gain*Q.Y ≤ l.magnitude f ∨
    ∃ H, InGraph P f H ∧ dim (planeIdeal P) = 3 ∧ planeX f ≤ 5 ∧ planeY f = 1)

theorem ZSite.of_screen (h : ∃ f d, PlaneLaw P f d ∧ Q.gain*Q.Y ≤ l.magnitude f) :
    ZSite l Q P := by
  obtain ⟨f,d,p,h⟩ := h
  exact ⟨f,d,p,.inl h⟩

theorem ZSite.of_graph {f : R} {d : ℕ} {H : Raw} (p : PlaneLaw P f d) (v : InGraph P f H)
    (hv : dim (planeIdeal P) = 3) (hx : planeX f ≤ 5) (hy : planeY f = 1) :
    ZSite l Q P := ⟨f,d,p,.inr ⟨H,v,hv,hx,hy⟩⟩

theorem rebatesZ (ht : Q.gain*Q.Y ≤ l.coeff * topRate)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = l.bill Q.E (ax P) P ∧ ZSite l Q P)
    (hb : ∀ {P : Ideal R} {a : Bool} {f : R} {d : ℕ} {H : Raw}, Parent P a →
      dim (planeIdeal P) = 3 → PlaneLaw P f d → InGraph P f H →
      planeX f ≤ 5 → planeY f = 1 → l.magnitude f < Q.gain*Q.Y →
      l.bill Q.E a P ≤ 2*Q.E*Q.V*Q.Y^2) :
    l.Rebates Q pool id w := by
  intro F prime _ _ _ hsmall _ I hI mem
  have hl := (div_lt_iff₀ Q.degree).mp hsmall
  have hfree : degreeOf 2 F = 0 := by
    by_contra hn
    have h₁ : (1:ℚ) ≤ degreeOf 2 F := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h₂ : topRate ≤ intrinsic F := (le_mul_of_one_le_right
      (show 0 ≤ topRate by norm_num [topRate]) h₁).trans (high_factor F)
    exact hl.not_ge (ht.trans ((mul_le_mul_of_nonneg_left h₂ l.positive.le).trans (l.rel F)))
  have one (P : Ideal R) (hP : P ∈ I) :
      F ∈ P ∧ (∃ H, Graph P H) ∧ w P ≤ 2*Q.E*Q.V*Q.Y^2 := by
    obtain ⟨hm,hw⟩ := mem P hP
    obtain ⟨hp,he,f,d,p,hr⟩ := hs P (hI hP) hw
    have hlow := lt_of_le_of_lt (l.dvd ((p.test F hfree).mp hm) prime.ne_zero) hl
    obtain ⟨H,v,hv,hx,hy⟩ := hr.resolve_left hlow.not_ge
    exact ⟨hm,⟨H,v.graph⟩,he.le.trans (hb hp hv p v hx hy hlow)⟩
  rcases I.eq_empty_or_nonempty with he|⟨P,hP⟩
  · rw [he,sum_empty]
    have he := zero_lt_one.trans Q.heavy
    have hv := Q.volume
    positivity
  obtain ⟨hm,⟨H,hg⟩,hu⟩ := one P hP
  rw [sum_eq_single_of_mem P hP]
  · exact hu
  intro P' hp' hne
  obtain ⟨h',⟨H',hg'⟩,_⟩ := one P' hp'
  exact (hne (graph_unique hg' hg prime hfree h' hm)).elim

theorem rebates_z (ht : Q.gain*Q.Y ≤ topRate)
    (hy : Q.Y = 34265/10000) (hv : Q.V = Dual.V)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = baseProjection.bill Q.E (ax P) P ∧ ZSite baseProjection Q P) :
    baseProjection.Rebates Q pool id w := by
  apply rebatesZ (ax:=ax) (by change _ ≤ 1*topRate; rwa [one_mul]) hs
  intro P a f d H hp _ q v hx hy' _
  change multiplier a Q.E*degreeG P ≤ _
  have he := zero_lt_one.trans Q.heavy
  refine (mul_le_mul (multiplier_le Q a) (graph_G hp q v hy' hx) (degreeG_nn hp) he.le).trans ?_
  rw [hy,hv]
  unfold Dual.V
  linarith only [he]


theorem ZSite.from_graph {f : R} {d : ℕ} {H : Raw} (p : PlaneLaw P f d) (v : InGraph P f H)
    (hv : dim (planeIdeal P) = 3) (hy : 1 ≤ planeY f) (ht : Q.gain*Q.Y ≤ weakTop) :
    ZSite baseProjection Q P := by
  by_cases hh : weakTop ≤ intrinsic f
  · exact ZSite.of_screen ⟨f,d,p,ht.trans hh⟩
  have h := lt_of_not_ge hh
  rw [p.intrinsic_eq,weakTop,Dual.V] at h
  have h₁ : (1 : ℚ) ≤ planeY f := by exact_mod_cast hy
  have h₂ : (planeY f:ℚ) ≤ planeX f := by exact_mod_cast p.xy
  have h₃ : planeY f = 1 := by
    by_contra hn
    have ha : (2 : ℚ) ≤ planeY f := by exact_mod_cast (show 2 ≤ planeY f by omega)
    linarith only [h,h₂,ha]
  have hx : planeX f ≤ 5 := by
    by_contra! hn
    have ha : (6 : ℚ) ≤ planeX f := by exact_mod_cast (show 6 ≤ planeX f by omega)
    linarith only [h,h₁,ha]
  exact ZSite.of_graph p v hv hx h₃
end Iris71.Geo.Weak
end
end

end UnitRevisedGatesWeak
