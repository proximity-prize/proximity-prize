-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.High050

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzResultant -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H J : Law} {i : Fin 4} {d : Exp4} {x y u v s q D E : ℕ}
theorem pderiv_index (hd : d ∈ (pderiv i H).support) :
    d + Finsupp.single i 1 ∈ H.support := by
  rw [mem_support_iff,coeff_pderiv] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
theorem jetDegree_le (hd : ∀ d ∈ H.support, d 0 + d 1 ≤ x) :
    jetDegree H ≤ x := by
  apply Finset.sup_le_iff.mpr
  intro d h
  change Finsupp.weight ![1,1,0,0] d ≤ x
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four]
  simpa using hd d h
theorem jetDegree_pderiv (i : Fin 4) (H : Law) :
    jetDegree (pderiv i H) ≤ jetDegree H := by
  apply jetDegree_le
  intro d hd
  have h := jet_index (pderiv_index hd)
  simp only [Finsupp.add_apply] at h
  omega
theorem degree0_jetDegree (H : Law) : degreeOf 0 H ≤ jetDegree H := by
  rw [degreeOf_eq_sup]
  exact Finset.sup_le_iff.mpr fun d hd => (Nat.le_add_right _ _).trans (jet_index hd)
theorem slope_degree (H : Law) : degreeOf 0 (pderiv 1 H) ≤ jetDegree H - 1 := by
  rw [degreeOf_eq_sup]
  apply Finset.sup_le_iff.mpr
  intro d hd
  have h := jet_index (pderiv_index hd)
  simp at h
  omega
theorem degree_contra (hn : J ≠ 0) (hlt : degreeOf i J < degreeOf i H) : ¬ H ∣ J := by
  rintro ⟨T,rfl⟩
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hlt
  omega
theorem pderiv_ne {H : Law} (h₀ : 0 < degreeOf i H) (h₁ : degreeOf i H < p) :
    pderiv i H ≠ 0 := by
  apply pderiv_ne_zero_of_natCast_ne_zero
  rw [Ne,CharP.cast_eq_zero_iff XField K1.p]
  intro hd
  exact h₁.not_ge (Nat.le_of_dvd h₀ hd)
theorem pderiv_proper (h₀ : 0 < degreeOf i H) (h₁ : degreeOf i H < p) :
    ¬ H ∣ pderiv i H := by
  exact degree_contra (pderiv_ne h₀ h₁)
    ((degreeOf_pderiv_le_sub_one i H).trans_lt (by omega))
def eliminate (H J : Law) : Law := pderiv 1 H * J - pderiv 1 J * H
theorem eliminate_ne (hir : Irreducible H) (hv : degreeOf 1 H = 1)
    (hnd : ¬ H ∣ J) : eliminate H J ≠ 0 := by
  have hp := pderiv_proper (i := 1) (H := H) (by omega) (by rw [hv]; decide)
  intro he
  have hdiv : H ∣ pderiv 1 H * J := by
    rw [sub_eq_zero.mp he]
    exact dvd_mul_left ..
  exact hnd ((hir.prime.dvd_or_dvd hdiv).resolve_left hp)
theorem slope_omit (hv : degreeOf 1 H ≤ 1) : degreeOf 1 (pderiv 1 H) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 H).trans (by omega))
theorem eliminate_omit (hv : degreeOf 1 H ≤ 1) (hw : degreeOf 1 J ≤ 1) :
    degreeOf 1 (eliminate H J) = 0 := by
  have h : degreeOf 1 (eliminate H J) ≤ 1 := by
    unfold eliminate
    refine (degreeOf_sub_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_))
    · rw [slope_omit hv,zero_add]; exact hw
    · rw [slope_omit hw,zero_add]; exact hv
  by_contra hne
  apply pderiv_ne (Nat.pos_of_ne_zero hne) (h.trans_lt (by decide))
  rw [eliminate,map_sub,pderiv_mul,pderiv_mul,
    pderiv_eq_zero_of_degreeOf_eq_zero (slope_omit hv),
    pderiv_eq_zero_of_degreeOf_eq_zero (slope_omit hw)]
  ring
theorem eliminate_degree (H J : Law) (i : Fin 4) :
    degreeOf i (eliminate H J) ≤ degreeOf i H + degreeOf i J := by
  unfold eliminate
  refine (degreeOf_sub_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_))
  · exact Nat.add_le_add_right (degreeOf_pderiv_le ..) _
  · rw [Nat.add_comm (degreeOf i H)]
    exact Nat.add_le_add_right (degreeOf_pderiv_le ..) _
theorem eliminate_degree0 (hx : jetDegree H ≤ x) (hy : jetDegree J ≤ y)
    (hp : 1 ≤ x) (hq : 1 ≤ y) : degreeOf 0 (eliminate H J) ≤ x + y - 1 := by
  unfold eliminate
  have h₁ := slope_degree H
  have h₂ := slope_degree J
  have h₃ := degree0_jetDegree H
  have h₄ := degree0_jetDegree J
  exact (degreeOf_sub_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans (by omega)))
theorem eliminate_height (H J : Law) :
    seedDegree (eliminate H J) ≤ seedDegree H + seedDegree J := by
  have h₂ := eliminate_degree H J 2
  have h₃ := Nat.mul_le_mul_left p (eliminate_degree H J 3)
  rw [Nat.mul_add] at h₃
  unfold seedDegree
  omega
theorem eliminate_counts (hH : Counts g Γ H) (hJ : Counts g Γ J) :
    Counts g Γ (eliminate H J) := by
  intro z hz
  rw [eliminate,map_sub,map_mul,map_mul,hH z hz,hJ z hz,mul_zero,mul_zero,sub_zero]
end Quartz71
end
end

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
open MvPolynomial Flow Atlas71 Atlas71.Multi Koala73.Geometry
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
    (ha : planeA F ≤ 400000) (hb : planeB F ≤ 30) (hf : On g s P Γ) :
    Γ.card ≤ 15000000000000 ∨ ∃ G, Realization F G g Γ := by
  obtain ⟨H,l⟩ := choose_lift q.prime.ne_zero
  by_cases hd : F ∣ includeRaw H
  · exact .inr (represent l hd q hf)
  exact .inl (lost r p hh ht q hy hx ha hb hf l hd)
end Iris71.Geo.Slope
end
end

/- QuartzPlan -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
abbrev d₀ : ℕ := 131071
abbrev sites : ℕ := 262144
abbrev target : ℕ := 178469
abbrev misses : ℕ := 192
abbrev slack : ℕ := 47206
abbrev cap : ℕ := 309350
abbrev far : ℕ := 214938
def cols (B w : ℕ) := ∑ l ∈ range (B+1), (min l w + 1)
def weights (B w : ℕ) := ∑ l ∈ range (B+1), l * (min l w + 1)
def area (B w m : ℕ) := ∑ l ∈ range (B+1),
  ∑ j ∈ range (min l w + 1), (m + min l w - l - 2*j)
def active (B w : ℕ) (limit : ℤ) :=
  ∑ l ∈ range (B+1), ((min l w + 1 : ℕ) : ℤ) * max 0 (limit - d₀ * (l : ℤ))
structure Plan where
  B : ℕ
  w : ℕ
  m : ℕ
  u : ℕ
  k : ℕ
  deriving DecidableEq
namespace Plan
variable (p : Plan)
def degree := p.B + 2*p.w
def time (t : ℤ) : ℤ := p.m * (target : ℤ) + p.u * (t-misses)
def big (t : ℤ) : ℤ :=
  cols p.B p.w * p.time t - d₀ * (weights p.B p.w : ℤ) -
    ((sites-t) * area p.B p.w p.m + t * area p.B p.w (p.m+p.u))
def small (x t : ℤ) : ℤ :=
  active (p.B-3) (p.w-1) (p.time t - 3*(d₀:ℤ) - x)
def bill (x t n : ℤ) : ℤ :=
  (sites-n) * area (p.B-3) (p.w-1) (p.m-1) +
    (n-x) * area (p.B-3) (p.w-1) (p.m-2) +
    (x-t) * area (p.B-3) (p.w-1) (p.m-3) +
    t * area (p.B-3) (p.w-1) (p.m+p.u-4)
def merit (r x t n : ℤ) : ℤ := p.k * p.big t - r * (p.small x t - p.bill x t n)
def regular : Prop := 3 ≤ p.B ∧ p.B ≤ 36 ∧ 1 ≤ p.w ∧ p.w ≤ 7 ∧ p.w ≤ p.B ∧
  17 ≤ p.m ∧ p.m ≤ 26 ∧ p.m+p.u = p.B+p.w ∧ 2 ≤ p.k ∧ p.k ≤ 26 ∧
  (10 + 89*(p.degree-1)) * (p.k+p.w) ≤ 79090
instance : Decidable p.regular := by unfold regular; infer_instance
end Plan
def interpolate (a b x y z : ℤ) : Prop := (a+b)*z = a*x+b*y
variable {a b x₀ x₁ x₂ t₀ t₁ t₂ n₀ n₁ n₂ : ℤ}
theorem interpolate.const (a b c : ℤ) : interpolate a b c c c := by
  unfold interpolate
  ring
theorem interpolate.sub (hx : interpolate a b x₀ x₁ x₂) (ht : interpolate a b t₀ t₁ t₂) :
    interpolate a b (x₀-t₀) (x₁-t₁) (x₂-t₂) := by
  unfold interpolate at *
  linear_combination hx - ht
theorem interpolate.add (hx : interpolate a b x₀ x₁ x₂) (ht : interpolate a b t₀ t₁ t₂) :
    interpolate a b (x₀+t₀) (x₁+t₁) (x₂+t₂) := by
  unfold interpolate at *
  linear_combination hx + ht
theorem interpolate.mul (hx : interpolate a b x₀ x₁ x₂) (c : ℤ) :
    interpolate a b (c*x₀) (c*x₁) (c*x₂) := by
  unfold interpolate at *
  linear_combination c * hx
theorem interpolate.mulR (hx : interpolate a b x₀ x₁ x₂) (c : ℤ) :
    interpolate a b (x₀*c) (x₁*c) (x₂*c) := by
  unfold interpolate at *
  linear_combination c * hx
theorem active_convex (B w : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : interpolate a b x₀ x₁ x₂) :
    (a+b)*active B w x₂ ≤ a*active B w x₀ + b*active B w x₁ := by
  rw [active,active,active,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  let k : ℤ := d₀ * (l : ℤ)
  have hu := hx.sub (interpolate.const a b k)
  have hh : (a+b) * max 0 (x₂-k) ≤ a * max 0 (x₀-k) + b * max 0 (x₁-k) := by
    by_cases h : 0 ≤ x₂-k
    · rw [max_eq_right h,show (a+b)*(x₂-k) = _ from hu]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) ha)
        (mul_le_mul_of_nonneg_left (le_max_right ..) hb)
    · rw [max_eq_left (le_of_not_ge h),mul_zero]
      exact add_nonneg (mul_nonneg ha (le_max_left ..)) (mul_nonneg hb (le_max_left ..))
  rw [mul_left_comm (a+b),mul_left_comm a,mul_left_comm b,← mul_add]
  exact mul_le_mul_of_nonneg_left hh (by positivity)
end Pressure
end Quartz71
end
end

/- QuartzPanel -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
abbrev Panel := MvPolynomial (Fin 4) L
abbrev Exp := Fin 4 →₀ ℕ
abbrev uVar : Panel := MvPolynomial.X 0
abbrev vVar : Panel := MvPolynomial.X 1
abbrev xVar : Panel := MvPolynomial.X 2
abbrev zVar : Panel := MvPolynomial.X 3
def jdeg (P : Panel) := weightedTotalDegree ![1,1,0,0] P
def ht (P : Panel) := weightedTotalDegree ![d₀,d₀,1,0] P
def grade (d : Exp) := d₀*(d 0 + d 1) + d 2
variable {P Q : Panel} {d : Exp} {i : Fin 4} {m n : ℕ}
theorem exp_weight (w : Fin 4 → ℕ) (d : Exp) :
    Finsupp.weight w d = d 0*w 0 + d 1*w 1 + d 2*w 2 + d 3*w 3 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four]
  simp only [smul_eq_mul]
theorem jdeg_le : jdeg P ≤ m ↔ ∀ d ∈ P.support, d 0 + d 1 ≤ m := by
  rw [jdeg,weightedTotalDegree,Finset.sup_le_iff]
  simp [exp_weight]
theorem ht_le : ht P ≤ m ↔ ∀ d ∈ P.support, grade d ≤ m := by
  rw [ht,weightedTotalDegree,Finset.sup_le_iff]
  simp [exp_weight,grade,Nat.add_mul,Nat.mul_comm d₀]
theorem jdeg_index (hd : d ∈ P.support) : d 0 + d 1 ≤ jdeg P := jdeg_le.mp le_rfl d hd
theorem height_index (hd : d ∈ P.support) : grade d ≤ ht P := ht_le.mp le_rfl d hd
theorem degree0 (P : Panel) : degreeOf 0 P ≤ jdeg P := by
  rw [degreeOf_eq_sup]
  exact Finset.sup_le_iff.mpr fun _ hd => (Nat.le_add_right ..).trans (jdeg_index hd)
theorem degree1 (P : Panel) : degreeOf 1 P ≤ jdeg P := by
  rw [degreeOf_eq_sup]
  exact Finset.sup_le_iff.mpr fun _ hd => (Nat.le_add_left ..).trans (jdeg_index hd)
theorem wt_var (w : Fin 4 → ℕ) (i : Fin 4) : weightedTotalDegree w (MvPolynomial.X i : Panel) =
    w i := by
  rw [MvPolynomial.X,weightedTotalDegree_monomial _ _ _ one_ne_zero,exp_weight]
  fin_cases i <;> simp
theorem wt_add (w : Fin 4 → ℕ) (P Q : Panel) :
    weightedTotalDegree w (P+Q) ≤ max (weightedTotalDegree w P) (weightedTotalDegree w Q) := by
  apply Finset.sup_le_iff.mpr
  intro d hd
  rcases mem_union.mp (support_add hd) with h|h
  · exact le_max_of_le_left (Finset.le_sup h)
  · exact le_max_of_le_right (Finset.le_sup h)
theorem wt_sum {ι : Type} (w : Fin 4 → ℕ) (s : Finset ι) (f : ι → Panel)
    (hf : ∀ i ∈ s, weightedTotalDegree w (f i) ≤ m) :
    weightedTotalDegree w (∑ i ∈ s, f i) ≤ m := by
  apply Finset.sup_le_iff.mpr
  intro d hd
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp (support_sum hd)
  exact (Finset.le_sup he).trans (hf i hi)
theorem monomial4 (d : Exp) (a : L) : monomial d a =
    MvPolynomial.C a * (uVar^(d 0) * vVar^(d 1) * xVar^(d 2) * zVar^(d 3)) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
theorem subst_monomial (f : Fin 4 → Panel) (d : Exp) (a : L) :
    bind₁ f (monomial d a) = MvPolynomial.C a *
      (f 0^(d 0) * f 1^(d 1) * f 2^(d 2) * f 3^(d 3)) := by
  simp only [monomial4,uVar,vVar,xVar,zVar,map_mul,map_pow,bind₁_C_right,bind₁_X_right]
theorem wt_subst (w : Fin 4 → ℕ) (P : Panel) (f : Fin 4 → Panel)
    (hf : ∀ d ∈ P.support,
      d 0 * weightedTotalDegree w (f 0) + d 1 * weightedTotalDegree w (f 1) +
      d 2 * weightedTotalDegree w (f 2) + d 3 * weightedTotalDegree w (f 3) ≤ m) :
    weightedTotalDegree w (bind₁ f P) ≤ m := by
  rw [P.as_sum,map_sum]
  apply wt_sum
  intro d hd
  rw [subst_monomial]
  refine (weightedTotalDegree_mul_le ..).trans ?_
  rw [weightedTotalDegree_C,zero_add]
  exact (weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
    ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
      ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
        (weightedTotalDegree_pow_le ..) (weightedTotalDegree_pow_le ..)))
      (weightedTotalDegree_pow_le ..))) (weightedTotalDegree_pow_le ..)).trans (hf d hd))
theorem derivative_index (hd : d ∈ (pderiv i P).support) :
    d + Finsupp.single i 1 ∈ P.support := by
  rw [mem_support_iff,coeff_pderiv] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
theorem jdeg_partial (i : Fin 4) (hi : i = 0 ∨ i = 1) (P : Panel) :
    jdeg (pderiv i P) ≤ jdeg P - 1 := by
  apply jdeg_le.mpr
  intro d hd
  have h := jdeg_index (derivative_index hd)
  rcases hi with rfl|rfl <;> simp at h <;> omega
theorem ht_partial (i : Fin 4) (hi : i = 0 ∨ i = 1) (P : Panel) :
    ht (pderiv i P) ≤ ht P - d₀ := by
  apply ht_le.mpr
  intro d hd
  have h := height_index (derivative_index hd)
  unfold grade at *
  rcases hi with rfl|rfl <;> simp at h <;> unfold d₀ at * <;> omega
end Pressure
end Quartz71
end
end

/- QuartzGrade -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {d : Exp} {i : Fin 4} {m n : ℕ}
theorem divide_iff : xVar^n ∣ P ↔ ∀ d ∈ P.support, n ≤ d 2 := by
  constructor
  · rintro ⟨Q,rfl⟩ d hd
    obtain ⟨a,ha,b,_,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
    rw [xVar,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
    rw [ha,Finsupp.add_apply,Finsupp.single_eq_same]
    exact Nat.le_add_right ..
  · intro h
    rw [P.as_sum]
    refine Finset.dvd_sum fun d hd => ?_
    rw [monomial4]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (h d hd)) _) _) _
theorem coeff_zero_of_divide (h : xVar^n ∣ P) (hd : d 2 < n) : P.coeff d = 0 := by
  by_contra he
  exact hd.not_ge (divide_iff.mp h d (mem_support_iff.mpr he))
theorem divide_partial (hi : i ≠ 2) (h : xVar^n ∣ P) : xVar^n ∣ pderiv i P := by
  refine divide_iff.mpr fun d hd => ?_
  have ht := divide_iff.mp h _ (derivative_index hd)
  simpa [hi] using ht
theorem divide_mul (h : xVar^m ∣ P) (h' : xVar^n ∣ Q) : xVar^(m+n) ∣ P*Q := by
  rw [pow_add]
  exact mul_dvd_mul h h'
theorem divide_cancel (h : xVar^(m+n) ∣ xVar^m*P) : xVar^n ∣ P := by
  rw [pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero _))).mp h
theorem divide_x (h : xVar^(n+1) ∣ xVar*P) : xVar^n ∣ P := by
  rw [add_comm n 1] at h
  exact divide_cancel (m := 1) (by rw [pow_one]; exact h)
theorem divide_product (h : xVar^n ∣ P) (hn : ¬xVar^(n+1) ∣ P)
    (hh : xVar^m ∣ P*Q) : xVar^(m-n) ∣ Q := by
  obtain ⟨R,rfl⟩ := h
  have hr : ¬ xVar ∣ R := by
    intro hc
    exact hn (by rw [pow_succ]; exact mul_dvd_mul_left _ hc)
  rcases le_total n m with he|he
  · apply (prime_X (i := (2 : Fin 4))).pow_dvd_of_dvd_mul_left _ hr
    apply divide_cancel (m := n)
    rw [Nat.add_sub_of_le he,← mul_assoc]
    exact hh
  · rw [Nat.sub_eq_zero_of_le he,pow_zero]
    exact one_dvd _
theorem divide_constant (c : L) (hc : c ≠ 0)
    (h : xVar^n ∣ MvPolynomial.C c * P) : xVar^n ∣ P := by
  have he : P = MvPolynomial.C c⁻¹ * (MvPolynomial.C c * P) := by
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
  rw [he]
  exact dvd_mul_of_dvd_right h _
def curtain (n : ℕ) : Submodule L Panel := (Ideal.span ({xVar^n} : Set Panel)).restrictScalars L
theorem mem_curtain : P ∈ curtain n ↔ xVar^n ∣ P := Ideal.mem_span_singleton
def trim (n : ℕ) : Panel →ₗ[L] Panel ⧸ curtain n := (curtain n).mkQ
theorem trim_zero : trim n P = 0 ↔ xVar^n ∣ P :=
  (Submodule.Quotient.mk_eq_zero _).trans mem_curtain
theorem trim_add (h : xVar^n ∣ P-Q) : trim n P = trim n Q :=
  sub_eq_zero.mp ((map_sub (trim n) P Q).symm.trans (trim_zero.mpr h))
end Pressure
end Quartz71
end
end

/- QuartzChart -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
structure Frame where
  α : L
  c₀ : L
  c₁ : L
namespace Frame
variable (A : Frame)
def center : Panel := MvPolynomial.C A.c₀ + MvPolynomial.C A.c₁ * zVar
def c (z : L) := A.c₀ + A.c₁*z
def fromHere : Fin 4 → Panel := ![A.center + xVar*uVar,uVar + xVar*vVar,
  xVar + MvPolynomial.C A.α,zVar]
def shift : Panel →ₐ[L] Panel := bind₁ A.fromHere
@[simp] theorem shift_C (a : L) : A.shift (MvPolynomial.C a) = MvPolynomial.C a := bind₁_C_right ..
@[simp] theorem shift_X (i : Fin 4) : A.shift (MvPolynomial.X i) = A.fromHere i := bind₁_X_right ..
@[simp] theorem shift_u : A.shift uVar = A.center + xVar*uVar := A.shift_X _
@[simp] theorem shift_v : A.shift vVar = uVar + xVar*vVar := A.shift_X _
@[simp] theorem shift_x : A.shift xVar = xVar + MvPolynomial.C A.α := A.shift_X _
@[simp] theorem shift_z : A.shift zVar = zVar := A.shift_X _
@[simp] theorem shift_center : A.shift A.center = A.center := by
  rw [center,map_add,map_mul,shift_C,shift_C,shift_z]
theorem shift_shape (P : Panel) :
    pderiv 0 (A.shift P) =
      xVar * A.shift (pderiv 0 P) + A.shift (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [shift_C,pderiv_C,map_zero,mul_zero,zero_add]
  | add P Q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | mul_X P j hp =>
    have ha : pderiv 0 (A.shift (MvPolynomial.X j)) =
        xVar * A.shift (pderiv 0 (MvPolynomial.X j)) + A.shift (pderiv 1 (MvPolynomial.X j)) := by
      fin_cases j <;>
        simp [fromHere,center,xVar,uVar,vVar,zVar,pderiv_X]
    rw [map_mul,pderiv_mul,pderiv_mul,pderiv_mul,hp,ha]
    simp only [map_add,map_mul]
    ring
theorem shift_slope (P : Panel) : pderiv 1 (A.shift P) = xVar * A.shift (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [shift_C,pderiv_C,map_zero,mul_zero]
  | add P Q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | mul_X P j hp =>
    have ha : pderiv 1 (A.shift (MvPolynomial.X j)) =
        xVar * A.shift (pderiv 1 (MvPolynomial.X j)) := by
      fin_cases j <;>
        simp [fromHere,center,xVar,uVar,vVar,zVar,pderiv_X]
    rw [map_mul,pderiv_mul,pderiv_mul,hp,ha]
    simp only [map_add,map_mul]
    ring
theorem shift₂ {P : Panel} (hv : pderiv 1 (pderiv 1 P) = 0) :
    pderiv 0 (pderiv 0 (A.shift P)) =
      xVar^2 * A.shift (pderiv 0 (pderiv 0 P)) +
      2*xVar * A.shift (pderiv 0 (pderiv 1 P)) := by
  have hx : pderiv 0 xVar = 0 := by simp [xVar,pderiv_X]
  rw [shift_shape,map_add,pderiv_mul,hx,shift_shape,shift_shape,hv,map_zero,pderiv_comm 1 0 P]
  ring
theorem shift₃ {P : Panel} (hv : pderiv 1 (pderiv 1 P) = 0) :
    pderiv 0 (pderiv 0 (pderiv 0 (A.shift P))) =
      xVar^3 * A.shift (pderiv 0 (pderiv 0 (pderiv 0 P))) +
      3*xVar^2 * A.shift (pderiv 0 (pderiv 0 (pderiv 1 P))) := by
  have hx : pderiv 0 xVar = 0 := by simp [xVar,pderiv_X]
  have hh : pderiv 0 (2 : Panel) = 0 := by
    have hc : (MvPolynomial.C (2:L) : Panel) = 2 := map_ofNat _ _
    rw [← hc,pderiv_C]
  rw [A.shift₂ hv,map_add,pderiv_mul,pderiv_pow,hx,pderiv_mul,pderiv_mul,hx,hh,
    shift_shape,shift_shape,pderiv_comm 1 0 (pderiv 0 P),pderiv_comm 1 0 P,
    pderiv_comm 1 0 (pderiv 1 P),hv,map_zero,map_zero]
  ring
end Frame
end Pressure
end Quartz71
end
end

/- QuartzMove -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def scale : Panel →ₐ[L] Panel := bind₁ ![xVar*uVar,uVar+xVar*vVar,xVar,zVar]
@[simp] theorem scale_C (a : L) : scale (MvPolynomial.C a) = MvPolynomial.C a := bind₁_C_right ..
@[simp] theorem scale_X (i : Fin 4) :
    scale (MvPolynomial.X i) = ![xVar*uVar,uVar+xVar*vVar,xVar,zVar] i := bind₁_X_right ..
@[simp] theorem scale_u : scale uVar = xVar*uVar := scale_X _
@[simp] theorem scale_v : scale vVar = uVar+xVar*vVar := scale_X _
@[simp] theorem scale_x : scale xVar = xVar := scale_X _
@[simp] theorem scale_z : scale zVar = zVar := scale_X _
namespace Frame
variable (A : Frame)
def move : Panel →ₐ[L] Panel := bind₁ ![uVar+A.center,vVar,xVar+MvPolynomial.C A.α,zVar]
@[simp] theorem move_C (a : L) : A.move (MvPolynomial.C a) = MvPolynomial.C a := bind₁_C_right ..
@[simp] theorem move_X (i : Fin 4) :
    A.move (MvPolynomial.X i) = ![uVar+A.center,vVar,xVar+MvPolynomial.C A.α,zVar] i := bind₁_X_right ..
@[simp] theorem move_u : A.move uVar = uVar+A.center := A.move_X _
@[simp] theorem move_v : A.move vVar = vVar := A.move_X _
@[simp] theorem move_x : A.move xVar = xVar + MvPolynomial.C A.α := A.move_X _
@[simp] theorem move_z : A.move zVar = zVar := A.move_X _
@[simp] theorem move_center (B : Frame) : A.move B.center = B.center := by
  rw [center,map_add,map_mul,move_C,move_C,move_z]
def reverse : Frame := ⟨-A.α,-A.c₀,-A.c₁⟩
@[simp] theorem reverse_reverse : A.reverse.reverse = A := by simp [reverse]
@[simp] theorem reverse_center : A.reverse.center = -A.center := by
  simp [reverse,center,neg_mul,add_comm]
@[simp] theorem move_back (P : Panel) : A.reverse.move (A.move P) = P := by
  have he : A.reverse.move.comp A.move = AlgHom.id L Panel := by
    ext i : 1
    fin_cases i <;> simp [reverse,center,uVar,vVar,xVar,zVar] <;> ring
  exact DFunLike.congr_fun he _
theorem shift_scale (P : Panel) : A.shift P = scale (A.move P) := by
  have he : A.shift = scale.comp A.move := by
    ext i : 1
    fin_cases i <;> simp [fromHere,center,uVar,vVar,xVar,zVar] <;> ring
  exact DFunLike.congr_fun he _
theorem move_wt (w : Fin 4 → ℕ) (P : Panel) {m : ℕ}
    (h : ∀ d ∈ P.support, d 0 * max (w 0) (w 3) + d 1*w 1 + d 2*w 2 + d 3*w 3 ≤ m) :
    weightedTotalDegree w (A.move P) ≤ m := by
  have hc : weightedTotalDegree w A.center ≤ w 3 := by
    refine (wt_add ..).trans (max_le ?_ ?_)
    · rw [weightedTotalDegree_C]; exact Nat.zero_le _
    · refine (weightedTotalDegree_mul_le ..).trans ?_
      rw [weightedTotalDegree_C,zero_add,wt_var]
  have hu : weightedTotalDegree w (uVar + A.center) ≤ max (w 0) (w 3) := by
    refine (wt_add ..).trans (max_le_max ?_ hc)
    rw [wt_var]
  have hx : weightedTotalDegree w (xVar + MvPolynomial.C A.α) ≤ w 2 := by
    refine (wt_add ..).trans ?_
    rw [wt_var,weightedTotalDegree_C,max_eq_left (Nat.zero_le _)]
  apply wt_subst
  intro d hd
  have hv : weightedTotalDegree w vVar ≤ w 1 := le_of_eq (wt_var ..)
  have hz : weightedTotalDegree w zVar ≤ w 3 := le_of_eq (wt_var ..)
  exact le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv))
    (Nat.mul_le_mul_left _ hx)) (Nat.mul_le_mul_left _ hz)) (h d hd)
theorem move_jdeg (P : Panel) : jdeg (A.move P) ≤ jdeg P := by
  apply A.move_wt
  intro d hd
  simpa using jdeg_index hd
theorem move_slope (P : Panel) : degreeOf 1 (A.move P) ≤ degreeOf 1 P := by
  rw [← weightedTotalDegree_piSingle]
  apply A.move_wt
  intro d hd
  have hh : d 1 ≤ degreeOf 1 P := degreeOf_le_iff.mp le_rfl _ hd
  simpa [Pi.single_apply] using hh
theorem move_seed (P : Panel) : degreeOf 3 (A.move P) ≤ degreeOf 3 P + jdeg P := by
  rw [← weightedTotalDegree_piSingle]
  apply A.move_wt
  intro d hd
  have hh : d 3 ≤ degreeOf 3 P := degreeOf_le_iff.mp le_rfl _ hd
  have hu := jdeg_index hd
  simp
  omega
end Frame
end Pressure
end Quartz71
end
end

/- QuartzRise -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def rise (d : Exp) := d + Finsupp.single 2 (d 0+d 1)
theorem rise_inj : Function.Injective rise := by
  intro d e h
  have h₀ := DFunLike.congr_fun h 0
  have h₁ := DFunLike.congr_fun h 1
  simp [rise] at h₀ h₁
  unfold rise at h
  rw [h₀,h₁] at h
  exact add_right_cancel h
def stretch (P : Panel) := ∑ d ∈ P.support, monomial (rise d) (P.coeff d)
def high (P : Panel) := ∑ d ∈ P.support, d 1 • monomial (rise d) (P.coeff d)
variable {P : Panel} {d : Exp} {n : ℕ}
theorem coeff_stretch (hd : d ∈ P.support) : (stretch P).coeff (rise d) = P.coeff d := by
  rw [stretch,coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
  intro e _ he
  rw [coeff_monomial,ite_eq_right (rise_inj.ne he)]
theorem coeff_high (hd : d ∈ P.support) (h : d 1 = 1) :
    (high P).coeff (rise d) = P.coeff d := by
  rw [high,coeff_sum,sum_eq_single_of_mem d hd,h,one_smul,coeff_monomial,ite_eq_left rfl]
  intro e _ he
  rw [coeff_smul,coeff_monomial,ite_eq_right (rise_inj.ne he),smul_zero]
theorem scale_mono (h : d 1 ≤ 1) (c : L) :
    vVar * pderiv 1 (scale (monomial d c)) = d 1 • monomial (rise d) c ∧
    xVar * monomial (rise d) c =
      xVar * scale (monomial d c) - uVar * pderiv 1 (scale (monomial d c)) := by
  rw [rise,monomial_add_single,monomial4]
  simp only [map_mul,map_pow,scale_C,scale_u,scale_v,scale_x,scale_z]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hd|hd <;>
    simp [hd,vVar,uVar,xVar,zVar,pderiv_X,pow_add,mul_pow] <;>
    (try constructor) <;> ring
theorem scale_top (h : degreeOf 1 P ≤ 1) :
    vVar * pderiv 1 (scale P) = high P ∧
    xVar * stretch P = xVar * scale P - uVar * pderiv 1 (scale P) := by
  have he : scale P = ∑ d ∈ P.support, scale (monomial d (P.coeff d)) := by
    rw [← map_sum,← P.as_sum]
  rw [he,map_sum,high,stretch,mul_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  constructor
  · exact sum_congr rfl fun d hd => (scale_mono (degreeOf_le_iff.mp h d hd) _).1
  · exact sum_congr rfl fun d hd => (scale_mono (degreeOf_le_iff.mp h d hd) _).2
theorem scale_bottom (h : degreeOf 1 P ≤ 1) (hq : xVar^(n+1) ∣ scale P)
    (hd : d ∈ P.support) :
    n ≤ d 2+d 0+d 1 ∧ (d 1 = 1 → n ≤ d 2+d 0) := by
  obtain ⟨ha,hb⟩ := scale_top h
  have hp := divide_partial (i := 1) (by decide) hq
  have hs : xVar^n ∣ stretch P :=
    divide_x (hb.symm ▸ dvd_sub (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hp _))
  have hh : xVar^(n+1) ∣ high P := ha ▸ dvd_mul_of_dvd_right hp _
  constructor
  · have he : rise d ∈ (stretch P).support :=
      mem_support_iff.mpr ((coeff_stretch hd).symm ▸ mem_support_iff.mp hd)
    simpa [rise,add_assoc] using divide_iff.mp hs _ he
  · intro hv
    have he : rise d ∈ (high P).support :=
      mem_support_iff.mpr ((coeff_high hd hv).symm ▸ mem_support_iff.mp hd)
    have hb' := divide_iff.mp hh _ he
    simp [rise,hv] at hb'
    omega
end Pressure
end Quartz71
end
end

/- QuartzContact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def mixed (P : Panel) := pderiv 0 (pderiv 1 P)
def tip (P : Panel) := pderiv 0 (mixed P)
theorem flat {P : Panel} (hv : degreeOf 1 P ≤ 1) : pderiv 1 (pderiv 1 P) = 0 :=
  pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
    ((degreeOf_pderiv_le_sub_one 1 P).trans (by omega)))
theorem mixed_ht (P : Panel) : ht (mixed P) ≤ ht P - 2*d₀ := by
  have h₀ := ht_partial 0 (.inl rfl) (pderiv 1 P)
  have h₁ := ht_partial 1 (.inr rfl) P
  rw [show 2*d₀ = d₀ + d₀ by ring, ← Nat.sub_sub]
  exact h₀.trans (Nat.sub_le_sub_right h₁ _)
theorem tip_ht (P : Panel) : ht (tip P) ≤ ht P - 3*d₀ := by
  have h₀ := ht_partial 0 (.inl rfl) (mixed P)
  have h₁ := mixed_ht P
  rw [show 3*d₀ = 2*d₀ + d₀ by ring, ← Nat.sub_sub]
  exact h₀.trans (Nat.sub_le_sub_right h₁ _)
theorem mixed_deg (P : Panel) : jdeg (mixed P) ≤ jdeg P - 2 := by
  have h₀ := jdeg_partial 0 (.inl rfl) (pderiv 1 P)
  have h₁ := jdeg_partial 1 (.inr rfl) P
  unfold mixed
  omega
theorem tip_deg (P : Panel) : jdeg (tip P) ≤ jdeg P - 3 := by
  have h₀ := jdeg_partial 0 (.inl rfl) (mixed P)
  have h₁ := mixed_deg P
  unfold tip
  omega
namespace Frame
variable {A : Frame} {P : Panel}
theorem mixed_dvd₂ (hv : degreeOf 1 P ≤ 1) (hq : xVar^2 ∣ A.shift P) :
    xVar^1 ∣ A.shift (mixed P) := by
  have hh := divide_partial (i := 0) (by decide) (divide_partial (i := 0) (by decide) hq)
  rw [A.shift₂ (flat hv)] at hh
  have hu := (dvd_add_right (dvd_mul_right _ _)).mp hh
  rw [mul_comm (2 : Panel),mul_assoc] at hu
  have hc : (2 : L) ≠ 0 := by
    change ((2 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  refine divide_constant _ hc ?_
  rw [show (MvPolynomial.C (2:L) : Panel) = 2 from map_ofNat _ _]
  exact divide_x hu
theorem tip_dvd₃ (hv : degreeOf 1 P ≤ 1) (hq : xVar^3 ∣ A.shift P) :
    xVar^1 ∣ A.shift (tip P) := by
  have hh := divide_partial (i := 0) (by decide)
    (divide_partial (i := 0) (by decide) (divide_partial (i := 0) (by decide) hq))
  rw [A.shift₃ (flat hv)] at hh
  have hu := (dvd_add_right (dvd_mul_right _ _)).mp hh
  rw [mul_comm (3 : Panel),mul_assoc] at hu
  have hc : (3 : L) ≠ 0 := by
    change ((3 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  refine divide_constant _ hc ?_
  rw [show (MvPolynomial.C (3:L) : Panel) = 3 from map_ofNat _ _]
  exact divide_cancel (m := 2) hu
theorem mixed_dvd₄ (hv : degreeOf 1 P ≤ 1) (hq : xVar^4 ∣ A.shift P) :
    xVar^2 ∣ A.shift (mixed P) := by
  have hh := divide_partial (i := 1) (by decide) hq
  rw [shift_slope] at hh
  have hu := divide_partial (i := 0) (by decide) (divide_x (n := 3) hh)
  rw [shift_shape,flat hv,map_zero,add_zero] at hu
  exact divide_x hu
end Frame
end Pressure
end Quartz71
end
end

/- QuartzSheet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Row := MvPolynomial (Fin 2) L
abbrev Ex := Fin 2 →₀ ℕ
def powers (n : ℕ × ℕ) : Ex := Finsupp.equivFunOnFinite.symm ![n.1,n.2]
@[simp] theorem powers₀ (a : ℕ × ℕ) : powers a 0 = a.1 := rfl
@[simp] theorem powers₁ (a : ℕ × ℕ) : powers a 1 = a.2 := rfl
theorem powers_inj : Function.Injective powers := by
  intro x y h
  exact Prod.ext (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
def points (u v : ℕ) : Finset Ex := ((range u) ×ˢ (range v)).image powers
variable {u v w n : ℕ} {d : Ex} {P Q : Row}
theorem mem_points : d ∈ points u v ↔ d 0 < u ∧ d 1 < v := by
  simp only [points,mem_image,mem_product,mem_range]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ha
  · intro h
    refine ⟨(d 0,d 1),h,?_⟩
    ext i
    fin_cases i <;> rfl
def rect (u v : ℕ) : Submodule L Row := restrictSupport L ↑(points u v)
theorem mem_rect : P ∈ rect u v ↔ ∀ d ∈ P.support, d 0 < u ∧ d 1 < v := by
  simp only [rect,mem_restrictSupport_iff,Set.subset_def,mem_coe,mem_points]
instance rect_finite (u v : ℕ) : Module.Finite L (rect u v) := by
  exact MvPolynomial.restrictSupport_finite (points u v).finite_toSet
theorem rect_finrank (u v : ℕ) : finrank L (rect u v) = u * v := by
  rw [rect,finrank_restrictSupport_finset,points,card_image_of_injective _ powers_inj,
    card_product,card_range,card_range]
theorem rect_of_degree (h₀ : degreeOf 0 P < u) (h₁ : degreeOf 1 P < v) : P ∈ rect u v :=
  mem_rect.mpr fun _ hd => ⟨(le_degreeOf_of_mem_support 0 hd).trans_lt h₀,
    (le_degreeOf_of_mem_support 1 hd).trans_lt h₁⟩
theorem degree_of_rect (h : P ∈ rect u v) (hp : P ≠ 0) :
    degreeOf 0 P < u ∧ degreeOf 1 P < v := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  obtain ⟨a,b⟩ := mem_rect.mp h m hm
  rw [degreeOf_eq_sup,degreeOf_eq_sup]
  exact ⟨(Finset.sup_lt_iff ((Nat.zero_le _).trans_lt a)).mpr fun d hd => (mem_rect.mp h d hd).1,
    (Finset.sup_lt_iff ((Nat.zero_le _).trans_lt b)).mpr fun d hd => (mem_rect.mp h d hd).2⟩
theorem rect_mul (h : P ∈ rect u v) (h₀ : u = 0 ∨ degreeOf 0 Q + u ≤ w)
    (h₁ : v = 0 ∨ degreeOf 1 Q + v ≤ n) : Q * P ∈ rect w n := by
  by_cases hp : P = 0
  · simp [hp]
  obtain ⟨a,b⟩ := degree_of_rect h hp
  refine rect_of_degree ((degreeOf_mul_le ..).trans_lt ?_) ((degreeOf_mul_le ..).trans_lt ?_)
  · omega
  · omega
variable {T : Type} [AddCommGroup T] [Module L T]
structure Clause (T : Type) [AddCommGroup T] [Module L T] where
  width : ℕ
  height : ℕ
  cols : ℕ
  rows : ℕ
  factor : Row
  ne : factor ≠ 0
  horizontal : cols = 0 ∨ degreeOf 0 factor + cols ≤ width
  vertical : rows = 0 ∨ degreeOf 1 factor + rows ≤ height
  lhs : T →ₗ[L] Row
  shape : ∀ a, lhs a ∈ rect width height
namespace Clause
def cost (c : Clause T) := c.width * c.height - c.cols * c.rows
abbrev source (c : Clause T) := ↥(rect c.cols c.rows)
abbrev target (c : Clause T) := ↥(rect c.width c.height)
variable {ι : Type}
def combine (C : ι → Clause T) :
    (T × ((i : ι) → (C i).source)) →ₗ[L] ((i : ι) → (C i).target) where
  toFun p i := ⟨(C i).lhs p.1 - (C i).factor * (p.2 i).val,
    Submodule.sub_mem _ ((C i).shape _)
      (rect_mul (p.2 i).property (C i).horizontal (C i).vertical)⟩
  map_add' p q := by
    ext i : 1
    apply Subtype.ext
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,map_add,mul_add]
    abel
  map_smul' a p := by
    ext i : 1
    apply Subtype.ext
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,map_smul,
      RingHom.id_apply,smul_sub,mul_smul_comm]
theorem select [Fintype ι] [Module.Finite L T] (C : ι → Clause T)
    (hc : ∑ i, (C i).cost < finrank L T) :
    ∃ a : T, a ≠ 0 ∧ ∀ i, (C i).factor ∣ (C i).lhs a := by
  have hd : finrank L ((i : ι) → (C i).target) <
      finrank L (T × ((i : ι) → (C i).source)) := by
    rw [finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
    simp only [target,source,rect_finrank]
    refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold cost; omega
  obtain ⟨⟨a,b⟩,hab,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := combine C) hd)
  have he (i : ι) : (C i).lhs a = (C i).factor * (b i).val := by
    have := congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hab) i)
    exact sub_eq_zero.mp this
  refine ⟨a,?_,fun i => ⟨(b i).val,he i⟩⟩
  intro ha
  apply hn
  refine Prod.ext ha ?_
  funext i
  apply Subtype.ext
  exact (mul_eq_zero.mp ((he i).symm.trans (ha ▸ map_zero _))).resolve_left (C i).ne
end Clause
end Sheet
end Quartz71
end
end

/- QuartzSeries -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Ix (B C : ℕ) := Fin (B+1) × Fin (C+1)
abbrev Series (B C D h : ℕ) :=
  (i : Ix B C) → ↥(Polynomial.degreeLT L (h - D * (i.1 : ℕ)))
instance finite_lt (n : ℕ) : Module.Finite L (Polynomial.degreeLT L n) :=
  Module.Finite.equiv (Polynomial.degreeLTEquiv L n).symm
variable {B C D h : ℕ}
theorem dimension (B C D h : ℕ) :
    finrank L (Series B C D h) =
      (C+1) * ∑ j : Fin (B+1), (h-D*(j:ℕ)) := by
  rw [finrank_pi_fintype,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv L _),finrank_pi,Fintype.card_fin,
    sum_const,card_univ,smul_eq_mul]
def read (Q : Series B C D h) (u : Polynomial L) (z : L) : Polynomial L :=
  ∑ i, (Q i).val * u ^ (i.1 : ℕ) * Polynomial.C z ^ (i.2 : ℕ)
theorem read_degree (Q : Series B C D h) {u : Polynomial L} (z : L) (hu : u.natDegree ≤ D) :
    (read Q u z).degree < h := by
  rw [← Polynomial.mem_degreeLT]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Polynomial.mem_degreeLT]
  by_cases hz : (Q i).val = 0
  · simp [hz]
  have hr := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
    (Polynomial.mem_degreeLT.mp (Q i).property)
  have h₁ := Polynomial.natDegree_mul_le (p := (Q i).val) (q := u ^ (i.1 : ℕ))
  rw [Polynomial.natDegree_pow] at h₁
  have h₂ := Nat.mul_le_mul_left (i.1 : ℕ) hu
  rw [Nat.mul_comm _ D] at h₂
  refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
  have hn := Polynomial.natDegree_mul_le (p := (Q i).val * u ^ (i.1 : ℕ))
    (q := Polynomial.C z ^ (i.2 : ℕ))
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_C] at hn
  omega
def key (i : Ix B C) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm
  ![(i.1 : ℕ),0,0,(i.2 : ℕ)]
theorem key_inj : Function.Injective (key (B := B) (C := C)) := by
  intro x y hxy
  exact Prod.ext (Fin.ext (DFunLike.congr_fun hxy 0)) (Fin.ext (DFunLike.congr_fun hxy 3))
def law (Q : Series B C D h) : Law :=
  ∑ i, monomial (key i) (algebraMap (Polynomial L) XField (Q i).val)
theorem law_ne {Q : Series B C D h} (hQ : Q ≠ 0) : law Q ≠ 0 := by
  intro he
  apply hQ
  funext i
  apply Subtype.ext
  apply RatFunc.algebraMap_injective L
  have hc := congrArg (fun P : Law => P.coeff (key i)) he
  change (law Q).coeff (key i) = (0 : Law).coeff (key i) at hc
  rw [law,coeff_sum,sum_eq_single_of_mem i (mem_univ _),coeff_monomial,ite_eq_left rfl] at hc
  · change algebraMap (Polynomial L) XField (Q i).val = algebraMap (Polynomial L) XField 0
    rw [map_zero]
    exact hc
  · intro j hj hne
    rw [coeff_monomial,ite_eq_right (fun h => hne (key_inj h))]
theorem law_lim (Q : Series B C D h) (j : Fin 4) (n : ℕ)
    (hk : ∀ i : Ix B C, key i j ≤ n) : degreeOf j (law Q) ≤ n := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i _ => ?_)
  by_cases hn : algebraMap (Polynomial L) XField (Q i).val = 0
  · simp [hn]
  · rw [degreeOf_monomial_eq _ _ hn]
    exact hk i
theorem law_degree (Q : Series B C D h) :
    degreeOf 0 (law Q) ≤ B ∧ degreeOf 1 (law Q) = 0 ∧ degreeOf 2 (law Q) = 0 ∧
    degreeOf 3 (law Q) ≤ C :=
  ⟨law_lim Q _ _ fun i => Nat.le_of_lt_succ i.1.isLt,
    Nat.eq_zero_of_le_zero (law_lim Q _ _ fun _ => le_rfl),
    Nat.eq_zero_of_le_zero (law_lim Q _ _ fun _ => le_rfl),
    law_lim Q _ _ fun i => Nat.le_of_lt_succ i.2.isLt⟩
theorem law_eval (Q : Series B C D h) (g : Decoders) (z : K) :
    eval (Curve.scalarPoint g z) (law Q) =
      algebraMap (Polynomial L) XField (read Q (liftPoly (g z)) (algebraMap K L z)) := by
  rw [law,read,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four,
    map_mul,map_mul,map_pow,map_pow,RatFunc.algebraMap_C]
  change _ * (physical (g z) ^ (i.1 : ℕ) * (0 : XField) ^ 0 * 0 ^ 0 *
    seed z ^ (i.2 : ℕ)) = _
  rw [pow_zero,mul_one,mul_one,← mul_assoc]
  rfl
end Sheet
end Quartz71
end
end

/- QuartzBand -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Wall := Polynomial Row
def Band (s u v : ℕ) (P : Wall) : Prop :=
  ∀ j, degreeOf 0 (P.coeff j) ≤ u + s*j ∧ degreeOf 1 (P.coeff j) ≤ v
variable {s u v w n : ℕ} {P Q : Wall}
theorem Band.mono (hP : Band s u v P) (hu : u ≤ w) (hv : v ≤ n) : Band s w n P :=
  fun j => ⟨(hP j).1.trans (Nat.add_le_add_right hu _),(hP j).2.trans hv⟩
theorem Band.add (hP : Band s u v P) (hQ : Band s u v Q) : Band s u v (P+Q) := by
  intro j
  rw [Polynomial.coeff_add]
  exact ⟨(degreeOf_add_le ..).trans (max_le (hP j).1 (hQ j).1),
    (degreeOf_add_le ..).trans (max_le (hP j).2 (hQ j).2)⟩
theorem Band.sum {ι : Type} (S : Finset ι) (f : ι → Wall)
    (hF : ∀ i ∈ S, Band s u v (f i)) : Band s u v (∑ i ∈ S, f i) := by
  intro j
  rw [Polynomial.finsetSum_coeff]
  exact ⟨(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi => (hF i hi j).1),
    (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi => (hF i hi j).2)⟩
theorem Band.mul (hP : Band s u v P) (hQ : Band s w n Q) :
    Band s (u+w) (v+n) (P*Q) := by
  intro j
  rw [Polynomial.coeff_mul]
  constructor
  · refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi => ?_)
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (hP i.1).1 (hQ i.2).1).trans ?_)
    rw [← mem_antidiagonal.mp hi,Nat.mul_add]
    omega
  · exact (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i _ =>
      (degreeOf_mul_le ..).trans (Nat.add_le_add (hP i.1).2 (hQ i.2).2))
theorem Band.C {R : Row} (h₀ : degreeOf 0 R ≤ u) (h₁ : degreeOf 1 R ≤ v) :
    Band s u v (Polynomial.C R) := by
  intro j
  cases j with
  | zero => simpa using And.intro h₀ h₁
  | succ j => simp
theorem Band.pow (hP : Band s u v P) (e : ℕ) : Band s (u*e) (v*e) (P^e) := by
  induction e with
  | zero =>
    rw [pow_zero,mul_zero,mul_zero,← map_one Polynomial.C]
    exact Band.C (by simp) (by simp)
  | succ j ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ]
    exact ih.mul hP
def axis : Wall := Polynomial.C (MvPolynomial.X 0)
def label : Wall := Polynomial.C (MvPolynomial.X 1)
def tangent (c : L) : Wall := Polynomial.C (MvPolynomial.C c) + axis * Polynomial.X
theorem axis_band : Band s 1 0 axis :=
  Band.C (R := MvPolynomial.X 0) (degreeOf_X_self 0).le
    (degreeOf_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)).le
theorem label_band : Band s 0 1 label :=
  Band.C (R := MvPolynomial.X 1)
    (degreeOf_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)).le (degreeOf_X_self 1).le
theorem tangent_band (c : L) : Band 1 0 0 (tangent c) := by
  refine Band.add (Band.C (by simp) (by simp)) ?_
  intro j
  rw [axis,Polynomial.coeff_C_mul_X]
  by_cases hj : j = 1
  · rw [ite_eq_left hj,hj,degreeOf_X_self,degreeOf_X_of_ne (by decide)]
    exact ⟨le_rfl,le_rfl⟩
  · simp [hj]
theorem scalar_band (s : ℕ) (P : Polynomial L) : Band s 0 0 (P.map MvPolynomial.C) := by
  intro j
  simp [Polynomial.coeff_map]
end Sheet
end Quartz71
end
end

/- QuartzWall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h : ℕ}
def site (α : L) (u : Wall) (Q : Series B C D h) : Wall :=
  ∑ i, ((Polynomial.taylor α (Q i).val).map MvPolynomial.C) *
    u ^ (i.1 : ℕ) * label ^ (i.2 : ℕ)
theorem site_band {u : Wall} {s v : ℕ} (hu : Band s v 0 u)
    (α : L) (Q : Series B C D h) : Band s (v*B) C (site α u Q) := by
  refine Band.sum _ _ fun i _ => ?_
  refine Band.mono (((scalar_band s (Polynomial.taylor α (Q i).val)).mul
    (hu.pow (i.1 : ℕ))).mul (label_band.pow (i.2 : ℕ))) ?_ ?_
  · simpa only [zero_mul,zero_add,add_zero] using Nat.mul_le_mul_left v (Nat.le_of_lt_succ i.1.isLt)
  · simpa only [zero_mul,zero_add,one_mul] using Nat.le_of_lt_succ i.2.isLt
def row (α : L) (u : Wall) (j : ℕ) : Series B C D h →ₗ[L] Row where
  toFun Q := (site α u Q).coeff j
  map_add' P Q := by
    simp only [site,Pi.add_apply,Submodule.coe_add,map_add,Polynomial.map_add,
      add_mul,sum_add_distrib,Polynomial.coeff_add]
  map_smul' a Q := by
    simp only [site,Pi.smul_apply,Submodule.coe_smul,map_smul,RingHom.id_apply]
    simp only [Polynomial.smul_eq_C_mul,Polynomial.map_mul,Polynomial.map_C,mul_assoc]
    rw [← mul_sum,Polynomial.coeff_C_mul,MvPolynomial.smul_eq_C_mul]
theorem row_slope (α c : L) (j : ℕ) (Q : Series B C D h) :
    row α (tangent c) j Q ∈ rect (j+1) (C+1) := by
  have ha := site_band (tangent_band c) α Q j
  simp only [zero_mul,zero_add,add_zero,one_mul] at ha
  exact rect_of_degree (Nat.lt_succ_of_le ha.1) (Nat.lt_succ_of_le ha.2)
theorem row_value (α : L) (j : ℕ) (Q : Series B C D h) :
    row α axis j Q ∈ rect (B+1) (C+1) := by
  have ha := site_band (s := 0) axis_band α Q j
  simp only [zero_mul,zero_add,add_zero,one_mul] at ha
  exact rect_of_degree (Nat.lt_succ_of_le ha.1) (Nat.lt_succ_of_le ha.2)
end Sheet
end Quartz71
end
end
