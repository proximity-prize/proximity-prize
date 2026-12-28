import ProximityPrize.SubmissionLower.RevisedPowers
set_option linter.all false
set_option Elab.async false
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
