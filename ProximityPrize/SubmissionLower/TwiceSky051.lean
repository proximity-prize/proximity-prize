-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky050
import ProximityPrize.SubmissionLower.TwiceNorth051
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisSlopeTranslate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Slope
open MvPolynomial
open Quartz71 (Law XField jetDegree Exp4)
open Submodule
local notation "v" => MvPolynomial.X
variable {G : Law} {u : Fin 4 → XField} {m : Exp4}
def offset (u : Fin 4 → XField) : Law →ₐ[XField] Law := aeval (fun i => v i-C (u i))
theorem offset_X (u : Fin 4 → XField) (i : Fin 4) : offset u (v i) = v i-C (u i) := aeval_X ..
theorem offset_inv (u : Fin 4 → XField) :
    (offset (-u)).comp (offset u) = AlgHom.id _ _ := by
  ext i : 1
  rw [AlgHom.comp_apply,offset_X,map_sub,offset_X]
  change v i-C (-u i)-offset (-u) (C (u i)) = v i
  rw [show offset (-u) (C (u i)) = C (u i) from aeval_C ..,map_neg]
  ring
def translate (u : Fin 4 → XField) : Law ≃ₐ[XField] Law :=
  AlgEquiv.ofAlgHom (offset u) (offset (-u)) (by simpa using offset_inv (-u)) (offset_inv u)
theorem offset_term (u : Fin 4 → XField) (a : Exp4) (i : Fin 4) :
    degreeOf i (offset u (monomial a 1)) ≤ a i := by
  have he : monomial a (1:XField) = v 0^(a 0)*v 1^(a 1)*v 2^(a 2)*v 3^(a 3) := by
    simp only [MvPolynomial.X_pow_eq_monomial,monomial_mul_monomial,one_mul]
    apply congrArg (fun m => monomial m (1:XField))
    ext j
    fin_cases j <;> simp
  have hk (j : Fin 4) : degreeOf i (offset u (v j) ^ a j) ≤
      a j*(if i=j then 1 else 0) := by
    apply (degreeOf_pow_le ..).trans
    apply Nat.mul_le_mul_left
    rw [offset_X]
    apply (degreeOf_sub_le ..).trans
    rw [degreeOf_X,degreeOf_C]
    exact max_le le_rfl (Nat.zero_le _)
  rw [he]
  simp only [map_mul,map_pow]
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add
    ((degreeOf_mul_le ..).trans (Nat.add_le_add
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (hk 0) (hk 1)))
      (hk 2))) (hk 3)).trans ?_)
  fin_cases i <;> simp
theorem offset_support (h : m ∈ (offset u G).support) :
    ∃ a ∈ G.support, ∀ i, m i ≤ a i := by
  let T := restrictSupport XField {d : Exp4 | ∃ a ∈ G.support, ∀ i, d i ≤ a i}
  have he : restrictSupport XField (G.support : Set Exp4) ≤ T.comap (offset u).toLinearMap := by
    rw [restrictSupport_eq_span]
    apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change offset u (monomial a 1) ∈ T
    apply (mem_restrictSupport_iff XField).mpr
    intro b hb
    exact ⟨a,ha,fun i => degreeOf_le_iff.mp (offset_term _ _ i) _ hb⟩
  have hx : offset u G ∈ T := he ((mem_restrictSupport_iff XField).mpr (fun _ hx => hx))
  exact (mem_restrictSupport_iff XField).mp hx h
theorem offset_degree (u : Fin 4 → XField) (G : Law) (i : Fin 4) :
    degreeOf i (offset u G) = degreeOf i G := by
  have h (u : Fin 4 → XField) (G : Law) : degreeOf i (offset u G) ≤ degreeOf i G := by
    apply degreeOf_le_iff.mpr
    intro m hm
    obtain ⟨a,ha,hb⟩ := offset_support hm
    exact (hb i).trans (degreeOf_le_iff.mp le_rfl _ ha)
  exact (h _ _).antisymm ((congrArg (degreeOf i)
    ((translate u).symm_apply_apply G)).ge.trans (h (-u) (offset u G)))
theorem offset_width (u : Fin 4 → XField) (G : Law) :
    jetDegree (offset u G) = jetDegree G := by
  have h (u : Fin 4 → XField) (G : Law) : jetDegree (offset u G) ≤ jetDegree G := by
    apply Quartz71.jetDegree_le
    intro m hm
    obtain ⟨a,ha,hb⟩ := offset_support hm
    exact (Nat.add_le_add (hb 0) (hb 1)).trans (Quartz71.jet_index ha)
  exact (h _ _).antisymm ((congrArg jetDegree
    ((translate u).symm_apply_apply G)).ge.trans (h (-u) (offset u G)))
theorem offset_value (u y : Fin 4 → XField) (G : Law) :
    eval y (offset u G) = eval (y-u) G := by
  have he : (aeval y).comp (offset u) = aeval (y-u) := by
    ext i
    rw [AlgHom.comp_apply,offset_X,map_sub,aeval_X,aeval_X,aeval_C];rfl
  rw [← aeval_eq_eval,← aeval_eq_eval]
  exact DFunLike.congr_fun he G
end Iris71.Geo.Slope
end
end

/- IrisSlopeEmbed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Slope
open MvPolynomial Flow _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
open Quartz71 (Law XField jetDegree Exp4)
open K1_14 (L liftPoly)
variable {G : Law} {F : R} {H : Raw}
def coeffEquiv : XField ≃+* BaseField := RatFunc.toFractionRingRingEquiv L
def coeffIn : XField →+* Ω := (algebraMap BaseField Ω).comp coeffEquiv.toRingHom
def embed : Law →+* R :=
  (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R).toRingHom.comp (MvPolynomial.map coeffIn)
theorem embed_apply (G : Law) : embed G = rename planeVar (MvPolynomial.map coeffIn G) := rfl
theorem physical_pre (hw : degreeOf 2 H = 0) : ∃ G : Law, embed G = includeRaw H := by
  obtain ⟨f,hf⟩ := exists_rename_eq_of_vars_subset_range H planeVar planeVar_inj
    (by
      intro i hi
      exact Fin.exists_succAbove_eq (by rintro rfl; exact (mem_vars_iff_degreeOf_ne_zero.mp hi) hw))
  obtain ⟨G,hG⟩ := (MvPolynomial.mapEquiv (Fin 4) coeffEquiv).surjective f
  change MvPolynomial.map coeffEquiv.toRingHom G = f at hG
  refine ⟨G,?_⟩
  rw [embed_apply,includeRaw,← hf,map_rename,← hG,map_map]
  rfl
theorem embed_degree (G : Law) (i : Fin 4) :
    degreeOf (planeVar i) (embed G) = degreeOf i G := by
  rw [embed_apply,degreeOf_rename_of_injective planeVar_inj,degreeOf_eq_sup,
    support_map_of_injective _ coeffIn.injective,←degreeOf_eq_sup]
theorem embed_width (G : Law) : planeX (embed G) = jetDegree G := by
  rw [embed_apply,plane_x]
  unfold Atlas71.Multi.tops Atlas71.Multi.wt
  rw [support_map_of_injective _ coeffIn.injective]
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    simpa [Atlas71.Multi.trapWeight] using Quartz71.jet_index hm
  apply Quartz71.jetDegree_le
  intro m hm
  simpa [Atlas71.Multi.trapWeight] using
    (Finset.le_sup (f:=Atlas71.Multi.trapWeight 0) hm)
theorem embed_unit (hu : IsUnit (embed G)) : IsUnit G := by
  have hn : G ≠ 0 := fun h => hu.ne_zero (by rw [h,map_zero])
  obtain ⟨u,_,he⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have hh : G.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    apply mem_vars_iff_degreeOf_ne_zero.mp hi
    rw [← embed_degree,he,degreeOf_C]
  have hG := vars_eq_empty_iff_eq_C.mp hh
  rw [hG]
  exact IsUnit.map C (isUnit_iff_ne_zero.mpr (fun h => hn (hG.trans (by rw [h,map_zero]))))
theorem embed_prime (hi : Irreducible (embed G)) : Irreducible G := by
  refine ⟨fun hu => hi.not_isUnit (hu.map embed),?_⟩
  intro a b he
  exact (hi.isUnit_or_isUnit (by rw [he,map_mul])).imp embed_unit embed_unit
theorem universal (h : Lift F H) (hw : degreeOf 2 F = 0) (hi : Irreducible F)
    (hd : F ∣ includeRaw H) : ∃ G : Law, Irreducible G ∧ embed G = includeRaw H ∧
      jetDegree G = planeX F ∧ degreeOf 1 G = planeY F ∧
      degreeOf 2 G = planeA F ∧ degreeOf 3 G = planeB F := by
  have hm (i : Fin 5) : degreeOf i (includeRaw H) = degreeOf i F :=
    le_antisymm (degreeOf_le_iff.mpr fun _ ht => degreeOf_le_iff.mp le_rfl _ (h.small ht))
      (var_dvd i hd h.ne)
  obtain ⟨G,hG⟩ := physical_pre ((raw_var 2 H).symm.trans ((hm 2).trans hw))
  obtain ⟨a,ha,he⟩ := h.proportional hd
  have hu : IsUnit (C a:R) := (isUnit_iff_ne_zero.mpr ha).map C
  have hh : Associated F (embed G) := ⟨hu.unit,by rw [hG,he,hu.unit_spec,mul_comm]⟩
  refine ⟨G,embed_prime (hh.irreducible_iff.mp hi),hG,?_,?_,?_,?_⟩
  · rw [← embed_width,hG]
    exact le_antisymm (Finset.sup_mono h.small) (width_dvd hd h.ne)
  · rw [← embed_degree,hG];exact hm 1
  · rw [← embed_degree,hG];exact hm 3
  · rw [← embed_degree,hG];exact hm 4
end Iris71.Geo.Slope
end
end

/- IrisSlopeLaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Slope
open MvPolynomial Flow
open Quartz71 (Law XField jetDegree Exp4 Counts)
open K1_14 (L liftPoly)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Soft.Twist (σ)
variable {G : Law} {F : R} {H : Raw}
variable {P : Ideal R} {c : Dual.Phase} {d h : ℕ} {g : Decoders} {s : K} {Γ t : Finset K}
def moveSeeds (s : K) : Fin 4 → XField := ![0,0,Quartz71.seed s,Quartz71.seed (σ s)]
theorem coeff_poly (q : Polynomial L) :
    coeffIn (algebraMap (Polynomial L) XField q) =
      algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField q) :=
  congrArg (algebraMap BaseField Ω)
    ((RatFunc.toFractionRingAlgEquiv L (Polynomial L)).commutes q)
theorem coeff_seed (z : K) : coeffIn (Quartz71.seed z) = label z := by
  rw [Quartz71.seed,← RatFunc.algebraMap_C,coeff_poly]
  rfl
theorem embed_at (g : Decoders) (s z : K) :
    point g s z ∘ planeVar = coeffIn ∘ (Quartz71.point g z-moveSeeds s) := by
  funext i
  fin_cases i
  · change point g s z 0 = coeffIn (Quartz71.physical (g z)-0)
    rw [sub_zero,Quartz71.physical,coeff_poly]
    rfl
  · change point g s z 1 = coeffIn (Quartz71.physical (Polynomial.derivative (g z))-0)
    have he : liftPoly (Polynomial.derivative (g z)) = Polynomial.derivative (liftPoly (g z)) :=
      (Polynomial.derivative_map ..).symm
    rw [sub_zero,Quartz71.physical,he,coeff_poly]
    rfl
  · change point g s z 3 = coeffIn (Quartz71.seed z-Quartz71.seed s)
    rw [map_sub,coeff_seed,coeff_seed,third]
  change point g s z 4 = coeffIn (Quartz71.seed (σ z)-Quartz71.seed (σ s))
  rw [map_sub,coeff_seed,coeff_seed,fourth]
theorem embed_eval (g : Decoders) (s z : K) (G : Law) :
    aeval (point g s z) (embed G) =
      coeffIn (eval (Quartz71.point g z) (offset (moveSeeds s) G)) := by
  rw [offset_value,embed_apply,aeval_rename,embed_at,aeval_eq_eval,eval_map,eval₂_comp]
structure Realization (F : R) (G : Law) (g : Decoders) (Γ : Finset K) : Prop where
  irred : Irreducible G
  width : jetDegree G = planeX F
  slope : degreeOf 1 G = planeY F
  first : degreeOf 2 G = planeA F
  second : degreeOf 3 G = planeB F
  samples : Counts g Γ G
theorem represent (l : Lift F H) (hd : F ∣ includeRaw H)
    (q : PlaneLaw P F d) (hf : On g s P Γ) : ∃ G, Realization F G g Γ := by
  obtain ⟨G,hi,he,hx,hy,ha,hb⟩ := universal l q.free q.irreducible hd
  refine ⟨offset (moveSeeds s) G,(MulEquiv.irreducible_iff (translate _)).mpr hi,
      (offset_width _ _).trans hx,(offset_degree _ _ _).trans hy,
      (offset_degree _ _ _).trans ha,(offset_degree _ _ _).trans hb,?_⟩
  intro z hz
  apply coeffIn.injective
  rw [← embed_eval,he,raw_eval,l.zeros _ _ _ (hf z hz _ q.mem),map_zero,map_zero]
theorem first_order (r : Radial.ValuePrice) (p : Packet g s t h) (hh : Tuning c h) (ht : Γ ⊆ t)
    (q : PlaneLaw P F d) (hy : planeY F = 1) (hx : planeX F ≤ 6)
    (ha : planeA F ≤ 450000) (hb : planeB F ≤ 30) (hf : On g s P Γ) :
    Γ.card ≤ 15000000000000 ∨ ∃ G, Realization F G g Γ := by
  obtain ⟨H,l⟩ := choose_lift q.prime.ne_zero
  by_cases hd : F ∣ includeRaw H
  · exact .inr (represent l hd q hf)
  exact .inl (lost r p hh ht q hy hx ha hb hf l hd)
end Iris71.Geo.Slope
end
end
end Twice
