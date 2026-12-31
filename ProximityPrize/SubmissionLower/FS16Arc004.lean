-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.FS16Arc003
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.Derivation.Basic
set_option linter.all false
set_option Elab.async false
section HalyardPrelude
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.FS16Halyard71
open MvPolynomial Finset Filter
open scoped Classical
abbrev J := Fin 4
abbrev Vec := J →₀ ℕ
variable {n a b c d : ℕ}
def vec (a b c d : ℕ) : Vec := Finsupp.equivFunOnFinite.symm ![a,b,c,d]
end Koala73.Geometry.FS16Halyard71
end
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.FS16Halyard71
open MvPolynomial Finset
open scoped Classical
variable {a b c d n : ℕ}
theorem portion (h : b+2*c+3*d ≤ 6*(n+1)) :
    ∃ r s t : ℕ, r ≤ b ∧ s ≤ c ∧ t ≤ d ∧ r+2*s+3*t ≤ 6 ∧
      b-r+2*(c-s)+3*(d-t) ≤ 6*n := by
  by_cases h₀ : b+2*c+3*d ≤ 6
  · exact ⟨b,c,d,by omega⟩
  by_cases h₁ : 2 ≤ d
  · exact ⟨0,0,2,by omega⟩
  by_cases h₂ : 3 ≤ c
  · exact ⟨0,3,0,by omega⟩
  by_cases h₃ : 6 ≤ b
  · exact ⟨6,0,0,by omega⟩
  by_cases h₄ : 1 ≤ d ∧ 3 ≤ b
  · exact ⟨3,0,1,by omega⟩
  by_cases h₅ : 2 ≤ c ∧ 2 ≤ b
  · exact ⟨2,2,0,by omega⟩
  by_cases h₆ : 1 ≤ c ∧ 4 ≤ b
  · exact ⟨4,1,0,by omega⟩
  exact ⟨0,0,1,by omega⟩
end Koala73.Geometry.FS16Halyard71
end
end HalyardPrelude

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterSlot71 -/
section
/-! Quotient multiplication on the truncated image of an ideal. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

theorem jet_mul (I J : Ideal (MvPolynomial σ E)) (hg : g ∈ thick x q) (n : ℕ) :
    jetLength I (Ideal.span {g} * J) x (n+q) ≤ jetLength I J x n := by
  let L := I ⊔ thick x (n+q+1)
  let B := I ⊔ thick x (n+1)
  let f : (MvPolynomial σ E ⧸ B) →ₗ[MvPolynomial σ E] (MvPolynomial σ E ⧸ L) :=
    Submodule.liftQ B
      ((Ideal.Quotient.mkₐ (MvPolynomial σ E) L).toLinearMap.comp
        (LinearMap.mulLeft (MvPolynomial σ E) g))
      (by
        intro p hp
        rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,
          AlgHom.toLinearMap_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
        rw [mul_add]
        refine Ideal.add_mem L (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ ha))
          (Ideal.mem_sup_right ?_)
        rw [show n+q+1=q+(n+1) by omega]
        exact thick_mul hg hb)
  let v := (f.restrictScalars E).domRestrict (slot I J x n)
  have he : slot I (Ideal.span {g} * J) x (n+q) ≤ LinearMap.range v := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨a,ha,rfl⟩ := Ideal.mem_span_singleton_mul.mp hp
    exact ⟨⟨_,slot_mem _ ha⟩,rfl⟩
  exact (Submodule.finrank_mono he).trans v.finrank_range_le

theorem jet_step (I J : Ideal (MvPolynomial σ E)) (hg : g ∈ thick x q) (n : ℕ) :
    jetLength I J x (n+q) ≤
    jetLength (I ⊔ Ideal.span {g} * J) J x (n+q) + jetLength I J x n := by
  have he : I ⊔ Ideal.span {g} * J ⊔ J = I ⊔ J := by
    rw [sup_assoc,sup_eq_right.mpr (show Ideal.span {g} * J ≤ J from Ideal.mul_le_right)]
  have h1 := split_jet I J x (n+q)
  have h2 := split_jet I (Ideal.span {g} * J) x (n+q)
  have h3 := split_jet (I ⊔ Ideal.span {g} * J) J x (n+q)
  rw [he] at h3
  have h4 := jet_mul I J hg n
  omega

end FS16Aster71
end
end

/- AsterPrime71 -/
section
/-! Prime splitting for weighted local length estimates. The degree used
here is the degree of the image under an arbitrary affine embedding. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

def RateCap (B : Embedding E σ τ) (I : Ideal (MvPolynomial σ E))
    (T : Finset J) (u : J → σ → E) (w : J → ℕ) (d : ℕ) (b : ℚ) :=
  ∀ P : Ideal (MvPolynomial σ E), I ≤ P → P.IsPrime → dim P = d →
    Cap (load P T u w) d (b*coeff B P d)

theorem RateCap.restrict (h : RateCap B I T u w d b) (hi : I ≤ P) :
    RateCap B P T u w d b :=
  fun Q hq => h Q (hi.trans hq)

omit [Finite σ] in
theorem split_not_prime (hp : ¬ P.IsPrime) (ht : P ≠ ⊤) :
    ∃ g, P < P ⊔ Ideal.span {g} ∧ P < P.colon {g} := by
  have he : ∃ f g, f*g ∈ P ∧ f ∉ P ∧ g ∉ P := by
    by_contra! h
    exact hp ⟨ht,fun {f g} hm => or_iff_not_imp_left.mpr (h f g hm)⟩
  obtain ⟨f,g,hfg,hf,hg⟩ := he
  refine ⟨g,lt_of_le_not_ge le_sup_left ?_,lt_of_le_not_ge Ideal.le_colon ?_⟩
  · exact fun h => hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  exact fun h => hf (h (Submodule.mem_colon_singleton.mpr hfg))

theorem RateCap.all (h : RateCap B I T u w d b) (hb : 0 ≤ b) (hd : 0 < d) (hI : dim I ≤ d) :
    Cap (load I T u w) d (b*coeff B I d) := by
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal (MvPolynomial σ E))) with
  | h I ih =>
    rcases hI.eq_or_lt with hI|hI
    · by_cases hp : I.IsPrime
      · exact h _ le_rfl hp hI
      have ht : I ≠ ⊤ := by
        rintro rfl
        simp [dim] at hI
        omega
      obtain ⟨g,ha,hc⟩ := split_not_prime hp ht
      have h₁ := ih _ ha (h.restrict ha.le) ((natDegree_affineHilbertPolynomial_le_of_le ha.le).trans_eq hI)
      have h₂ := ih _ hc (h.restrict hc.le) ((natDegree_affineHilbertPolynomial_le_of_le hc.le).trans_eq hI)
      refine Cap.plus (load_subadd g) h₁ h₂ ?_
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (coeff_step hI.le g) hb
    rw [coeff_lower hI,mul_zero]
    exact load_lower_dim hI

theorem RateCap.bound (h : RateCap B I T u w d b) (hb : 0 ≤ b) (hd : 0 < d)
    (hP : I ≤ P) (hp : dim P ≤ d) (hc : b*coeff B P d ≤ c) :
    Cap (load P T u w) d c :=
  cap_mono ((h.restrict hP).all hb hd hp) (fun _ => le_rfl) hc

theorem cut_drop (hp : P.IsPrime) (hg : g ∉ P) :
    dim (P ⊔ Ideal.span {g}) ≤ dim P - 1 :=
  (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg le_rfl).1

theorem coeff_principal (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P)
    (h : B.lifts g l) :
    coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ l*(d:ℚ)*coeff B P d := by
  obtain ⟨a,ha,rfl⟩ := h
  have hp' : (B.pull P).IsPrime := Ideal.comap_isPrime _ _
  have hg' : a ∉ B.pull P := hg
  have hd' : dim (B.pull P) = d := (B.dimension P).trans hd
  have hc := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hp' hg' le_rfl).2
  change (affineHilbertPolynomial (B.pull P)).natDegree = d at hd'
  rw [hd',Polynomial.leadingCoeff,hd'] at hc
  rw [coeff,B.pull_span]
  refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (coeff_nonneg hd.le))
  exact_mod_cast ha

end FS16Aster71
end
end

/- AsterParameters71 -/
section
/-! A list of local parameters multiplies the denominator of the
leading coefficient by its length factorial and the product of orders. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

def cutList : List (MvPolynomial σ E) → Ideal (MvPolynomial σ E)
  | [] => ⊥
  | g::L => Ideal.span {g} ⊔ cutList L

theorem jet_parameters (hq : 0 < q) (L : List (MvPolynomial σ E))
    (hg : ∀ g ∈ L,g ∈ thick x q)
    (h : Cap (jetLength (I ⊔ cutList L * J) J x) 0 a) :
    Cap (jetLength I J x) L.length
      (a / (q^L.length * (Nat.factorial L.length:ℚ))) := by
  induction L generalizing I with
  | nil =>
    simpa [cutList] using h
  | cons g L ih =>
    rw [cutList,Ideal.sup_mul,←sup_assoc] at h
    have hh := ih (fun f hf => hg f (List.mem_cons_of_mem _ hf)) h
    rw [List.length_cons]
    apply accumulate (jet_step I J (hg g (by simp))) _ hq (Nat.succ_pos _)
      (c := a / (q^L.length * (Nat.factorial L.length:ℚ)))
    · rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
      have hp : (q:ℚ) ≠ 0 := by positivity
      have hL : (L.length+1:ℕ) ≠ 0 := Nat.succ_ne_zero _
      have hL' : ((L.length+1:ℕ):ℚ) ≠ 0 := by exact_mod_cast hL
      have hv : (Nat.factorial L.length:ℚ) ≠ 0 := by positivity
      apply le_of_eq
      field_simp
    · exact hh

theorem jet_parameters_full (hp : P.IsPrime) (hd : dim P = d) (hJ : ¬ J ≤ P) (hd' : 0 < d)
    (hq : 0 < q) (L : List (MvPolynomial σ E)) (hl : L.length = d)
    (hg : ∀ g ∈ L,g ∈ thick x q)
    (h : Cap (jetLength (P ⊔ cutList L * J) J x) 0 a) :
    Cap (localSize P x) d (a / (q^d * (Nat.factorial d:ℚ))) := by
  obtain ⟨g,hgJ,hgP⟩ := Set.not_subset.mp hJ
  have h' : dim (P ⊔ J) < d := by
    have ht : P ⊔ Ideal.span {g} ≤ P ⊔ J :=
      sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hgJ) P
    have hc : dim (P ⊔ J) ≤ dim P - 1 :=
      (natDegree_affineHilbertPolynomial_le_of_le ht).trans (cut_drop hp hgP)
    omega
  have hi := jet_parameters hq L hg h
  rw [hl] at hi
  refine Cap.plus (c:=0) (F:=localSize (P ⊔ J) x) (G:=jetLength P J x)
    (fun n => (split_jet P J x n).le) ?_ hi (by simp)
  refine cap_raise (c := (affineHilbertPolynomial (P ⊔ J)).leadingCoeff) ?_ h' (le_refl 0)
  refine ⟨affineHilbertPolynomial (P ⊔ J),le_rfl,le_rfl,?_⟩
  filter_upwards [eventually_eval_affineHilbertPolynomial (P ⊔ J)] with n hn
  rw [hn]
  exact_mod_cast local_hilbert (P ⊔ J) x n

end FS16Aster71
end
end

/- AsterSpot71 -/
section
/-! Simultaneous separation by a finite-dimensional space of forms. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

def lands (P J : Ideal (MvPolynomial σ E)) (x : σ → E) (t : ℕ) :=
  P ⊔ thick x t * J

def spot (P J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (x : σ → E) (t : ℕ) :=
  (Ideal.Quotient.mkₐ E (lands P J x t)).toLinearMap.domRestrict V

def spotRank (P J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (x : σ → E) (t : ℕ) :=
  Module.finrank E (LinearMap.range (spot P J V x t))

structure Separates (P J : Ideal (MvPolynomial σ E))
    (V : Submodule E (MvPolynomial σ E)) (T : Finset ι) (u : ι → σ → E) (t : ℕ) : Prop where
  included : V ≤ J.restrictScalars E
  split : ∀ z ∈ T,∀ p ∈ J,∃ v ∈ V,p-v ∈ lands P J (u z) t ∧
    ∀ y ∈ T,y ≠ z → v ∈ lands P J (u y) t

variable [FiniteDimensional E V]
theorem Separates.total (h : Separates P J V T u t) :
    (∑ z ∈ T, spotRank P J V (u z) t) ≤ Module.finrank E V := by
  let f (z : T) := spot P J V (u z) t
  let F := LinearMap.pi fun z => (f z).rangeRestrict
  have hs : Function.Surjective F := by
    intro a
    have he (z : T) : ∃ v : V, (f z).rangeRestrict v = a z ∧
        ∀ y : T,y ≠ z → (f y).rangeRestrict v = 0 := by
      obtain ⟨p,hp'⟩ := (a z).property
      have hp : (f z).rangeRestrict p = a z := Subtype.ext hp'
      obtain ⟨v,hv,hz,hy⟩ := h.split z z.property p (h.included p.property)
      refine ⟨⟨v,hv⟩,?_,?_⟩
      · rw [←hp]
        exact Subtype.ext (Ideal.Quotient.eq.mpr hz).symm
      · intro y hn
        exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
          (hy y y.property (fun hh => hn (Subtype.ext hh))))
    choose v hv hw using he
    refine ⟨∑ z : T,v z,?_⟩
    funext z
    change (f z).rangeRestrict _ = _
    rw [map_sum,sum_eq_single z]
    · exact hv _
    · exact fun y _ hn => hw _ _ (Ne.symm hn)
    · simp
  let _ : ∀ z : T, Module.Free E (LinearMap.range (f z)) := fun z => inferInstance
  let _ : ∀ z : T, Module.Finite E (LinearMap.range (f z)) := fun z => inferInstance
  have hh := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi_fintype] at hh
  rw [←sum_coe_sort]
  exact hh

theorem Separates.one (h : Separates P J V T u t) {z : ι} (hz : z ∈ T)
    (hi : lands P J (u z) t ≤ I ⊔ thick (u z) (n+1)) :
    jetLength I J (u z) n ≤ spotRank P J V (u z) t := by
  let A := spot P J V (u z) t
  let B := (Ideal.Quotient.factorₐ E hi).toLinearMap.domRestrict (LinearMap.range A)
  have he : slot I J (u z) n ≤ LinearMap.range B := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨v,hv,he,_⟩ := h.split z hz p hp
    exact ⟨A.rangeRestrict ⟨v,hv⟩,(Ideal.Quotient.eq.mpr (hi he)).symm⟩
  exact (Submodule.finrank_mono he).trans B.finrank_range_le

end FS16Aster71
end
end

/- AsterSpotCost71 -/
section
/-! A local parameter estimate for simultaneous point conditions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

def Sourced (P : Ideal (MvPolynomial σ E)) (x : σ → E) (d q t : ℕ) : Prop :=
  ∃ L : List (MvPolynomial σ E), L.length = d ∧
    (∀ g ∈ L,g ∈ thick x q) ∧ ∀ n, thick x t ≤ P ⊔ cutList L ⊔ thick x (n+1)

theorem cap_load {a : ι → ℚ} (h : ∀ z ∈ T,Cap (localSize P (u z)) d (a z)) :
    Cap (load P T u (fun _ => 1)) d (∑ z ∈ T,a z) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp,by simp,?_⟩
    simp [load]
  | @insert z T hz ih =>
    rw [sum_insert hz]
    exact Cap.plus (fun n => by simp [load,hz]) (h z (mem_insert_self ..))
      (ih fun y hy => h y (mem_insert_of_mem hy)) le_rfl

variable [FiniteDimensional E V]

theorem Separates.cost (h : Separates P J V T u t)
    (hp : P.IsPrime) (hd : dim P = d) (hd' : 0 < d) (hJ : ¬ J ≤ P) (hq : 0 < q)
    (hs : ∀ z ∈ T,Sourced P (u z) d q t) :
    Cap (load P T u (fun _ => 1)) d
      (Module.finrank E V / ((q:ℚ)^d * (Nat.factorial d:ℚ))) := by
  let c (z : ι) := (spotRank P J V (u z) t:ℚ) / (q^d * (Nat.factorial d:ℚ))
  have hb : (∑ z ∈ T,c z) ≤
      Module.finrank E V / ((q:ℚ)^d * (Nat.factorial d:ℚ)) := by
    unfold c
    rw [←sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h.total
  refine cap_mono (cap_load ?_) (fun _ => le_rfl) hb
  intro z hz
  obtain ⟨L,hl,hg,he⟩ := hs z hz
  apply jet_parameters_full hp hd hJ hd' hq L hl hg
  refine ⟨Polynomial.C (spotRank P J V (u z) t:ℚ),by simp,by simp,?_⟩
  filter_upwards with n
  rw [Polynomial.eval_C]
  apply Nat.cast_le.mpr
  apply h.one hz
  refine sup_le (le_sup_left.trans le_sup_left) ?_
  have hh := Ideal.mul_mono (he n) (le_refl J)
  rw [Ideal.sup_mul,Ideal.sup_mul] at hh
  exact hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) Ideal.mul_le_left)

end FS16Aster71
end
end

/- AsterReduced71 -/
section
/-! Reduction of powers of a point ideal by a list of linear forms. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

theorem cutList_power {L : List (MvPolynomial σ E)} (h : 0 < L.length) (q : ℕ) :
    cutList L ^ (L.length*q) ≤ cutList (L.map (fun g => g^q)) := by
  induction L with
  | nil => simp at h
  | cons g L ih =>
    rw [List.map_cons,List.length_cons,Nat.succ_mul,add_comm,cutList,cutList]
    by_cases h' : L.length = 0
    · have hL := List.length_eq_zero_iff.mp h'
      subst L
      simp [cutList,Ideal.span_singleton_pow]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup ?_ (ih (by omega)))
    rw [Ideal.span_singleton_pow]

theorem reduced_once (hA : A ≤ D) (h : D^(t+1) ≤ P ⊔ A*D^t ⊔ D^(t+2)) (i : ℕ) :
    D^(t+i) ≤ P ⊔ A^i ⊔ D^(t+i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he : D^(t+i.succ) = D^(t+1) * D^i := by rw [←pow_add];congr 1;omega
    rw [he]
    have hh := Ideal.mul_mono h (le_refl (D^i))
    rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_add D t i,←pow_add D (t+2) i] at hh
    refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
      (le_sup_left.trans le_sup_left)) ?_) ?_)
    · have hu := Ideal.mul_mono (le_refl A) ih
      rw [Ideal.mul_sup,Ideal.mul_sup,←pow_succ'] at hu
      refine hu.trans (sup_le (sup_le (Ideal.mul_le_right.trans
        (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)) ?_)
      exact (Ideal.mul_mono hA (le_refl (D^(t+i+1)))).trans (by
        rw [←pow_succ',show t+i+1+1=t+i.succ+1 by omega];exact le_sup_right)
    · rw [show t+2+i=t+i.succ+1 by omega];exact le_sup_right

theorem thicken_lift (h : D^t ≤ A ⊔ D^(t+1)) (i : ℕ) : D^t ≤ A ⊔ D^i := by
  by_cases hi : i ≤ t
  · exact (Ideal.pow_le_pow_right hi).trans le_sup_right
  suffices ∀ j, D^t ≤ A ⊔ D^(t+j) from by simpa [Nat.add_sub_cancel' ((lt_of_not_ge hi).le)] using this (i-t)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := Ideal.mul_mono h (le_refl (D^j))
    rw [Ideal.sup_mul,←pow_add,←pow_add] at hh
    refine ih.trans (sup_le le_sup_left (hh.trans ?_))
    rw [show t+1+j=t+j.succ by omega]
    exact sup_le_sup Ideal.mul_le_left le_rfl

end FS16Aster71
end
end

/- AsterReducedBy71 -/
section
/-! The parameter property used for a point of a component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

def ReducedBy (P : Ideal (MvPolynomial σ E)) (x : σ → E) (d t : ℕ) : Prop :=
  ∃ L : List (MvPolynomial σ E),L.length = d ∧ cutList L ≤ thick x 1 ∧
    (thick x 1)^(t+1) ≤ P ⊔ cutList L * (thick x 1)^t ⊔ (thick x 1)^(t+2)

theorem cutList_sub {L : List (MvPolynomial σ E)} (h : cutList L ≤ A)
    {g : MvPolynomial σ E} (hg : g ∈ L) : g ∈ A := by
  induction L with
  | nil => simp at hg
  | cons g' L ih =>
    rw [cutList,sup_le_iff] at h
    rcases List.mem_cons.mp hg with he|hh
    · subst g'
      exact h.1 (Ideal.mem_span_singleton_self _)
    · exact ih h.2 hh

theorem ReducedBy.sourced (h : ReducedBy P x d t) (hd : 0 < d)
    (q : ℕ) {m : ℕ} (hm : t+d*q ≤ m) : Sourced P x d q m := by
  obtain ⟨L,rfl,hl,hred⟩ := h
  refine ⟨L.map (fun g => g^q),List.length_map _,?_,?_⟩
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact thick_pow x q (Ideal.pow_mem_pow (cutList_sub hl hf) _)
  intro n
  have hh := reduced_once hl hred (L.length*q)
  rw [thick_eq_pow x m,thick_eq_pow x (n+1)]
  exact (Ideal.pow_le_pow_right hm).trans ((thicken_lift hh (n+1)).trans
    (sup_le_sup (sup_le_sup le_rfl (cutList_power hd q)) le_rfl))

end FS16Aster71
end
end

/- AsterSmaller71 -/
section
/-! The rank price depends only on the image in the fraction field.
Polynomial lifts of products can have many unnecessary relations. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

variable {F : Type} [AddCommGroup F] [Module E F] {U : Submodule E F}
  [FiniteDimensional E U] {π : MvPolynomial σ E →ₗ[E] F}

theorem Separates.smaller (h : Separates P J V T u t)
    (hπ : LinearMap.ker π ≤ P.restrictScalars E)
    (hv : ∀ p ∈ V,π p ∈ U) :
    ∃ W : Submodule E (MvPolynomial σ E), FiniteDimensional E W ∧
      Module.finrank E W ≤ Module.finrank E U ∧ Separates P J W T u t := by
  let f := π.domRestrict V
  let hU : LinearMap.range f ≤ U := by
    rintro _ ⟨p,rfl⟩
    exact hv p p.property
  let _ := Submodule.finiteDimensional_of_le hU
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let w := V.subtype.comp g
  refine ⟨LinearMap.range w,inferInstance,w.finrank_range_le.trans
    (Submodule.finrank_mono hU),?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact h.included (g p).property
  intro z hz p hp
  obtain ⟨v,hv,hz',hy⟩ := h.split z hz p hp
  let y := f.rangeRestrict ⟨v,hv⟩
  have hw : v-w y ∈ P := by
    apply hπ
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    have he : f.rangeRestrict (g y) = y := DFunLike.congr_fun hg y
    exact congrArg Subtype.val he.symm
  refine ⟨w y,LinearMap.mem_range_self _ _,?_,?_⟩
  · have hh := Ideal.add_mem (lands P J (u z) t) hz' (Ideal.mem_sup_left hw)
    rwa [sub_add_sub_cancel] at hh
  · intro z' hz' hn
    have hh := Ideal.sub_mem (lands P J (u z') t) (hy _ hz' hn) (Ideal.mem_sup_left hw)
    rwa [sub_sub_cancel] at hh

end FS16Aster71
end
end

/- AsterDensity71 -/
section
/-! Local density consequence of degree-bounded separation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

def Covered (P : Ideal (MvPolynomial σ E)) (T : Finset ι) (u : ι → σ → E)
    (F : ℕ → ℕ) : Prop :=
  ∃ l : ℕ,∀ t n : ℕ,7*t+l ≤ n →
    ∃ (J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E)),
      ¬ J ≤ P ∧ FiniteDimensional E V ∧ Module.finrank E V ≤ F n ∧ Separates P J V T u t

theorem Covered.mass {F : ℕ → ℕ} (h : Covered P T u F)
    (hp : P.IsPrime) (hd : dim P = d) (hd' : 0 < d)
    (hs : ∀ z ∈ T,∃ t,ReducedBy P (u z) d t)
    (hF : Cap F d a) (hb : a*((7*d+1:ℕ):ℚ)^d < b*(d.factorial:ℚ)) :
    Cap (load P T u (fun _ => 1)) d b := by
  obtain ⟨l,hl⟩ := h
  let r := 7*d+1
  let c : ℚ := b*(d.factorial:ℚ)/(r:ℚ)^d
  have hr : 0 < r := Nat.succ_pos _
  have hc : a < c := (lt_div_iff₀ (by positivity : 0 < (r:ℚ)^d)).mpr hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hF.strict hc)
  choose! m hm using hs
  let L := T.sup m
  let q := 7*L+l+N+1
  have hq : 0 < q := Nat.succ_pos _
  have hq' : N ≤ r*q := (show N ≤ q by unfold q;omega).trans (Nat.le_mul_of_pos_left _ hr)
  have hq'' : 7*(L+d*q)+l ≤ r*q := by
    unfold r
    rw [add_mul,one_mul,mul_add,mul_assoc]
    unfold q
    omega
  obtain ⟨J,V,hJ,hV,hw,hsep⟩ := hl _ _ hq''
  have hrank := (hsep.cost hp hd hd' hJ hq (fun z hz =>
    (hm z hz).sourced hd' q (Nat.add_le_add_right (le_sup hz) _)))
  refine cap_mono hrank (fun _ => le_rfl) ?_
  rw [div_le_iff₀ (by positivity : 0 < (q:ℚ)^d * d.factorial)]
  refine (show (Module.finrank E V:ℚ) ≤ F (r*q) by exact_mod_cast hw).trans
    ((hN _ hq').le.trans (le_of_eq ?_))
  rw [Nat.cast_mul,mul_pow]
  unfold c
  have hR : (r:ℚ)^d ≠ 0 := by positivity
  field_simp

end FS16Aster71
end
end

/- AsterDelta71 -/
section
/-! Differentiation on the coefficient field lifted to multivariate
polynomials with arbitrary polynomial velocities. -/
set_option maxHeartbeats 800000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace FS16Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {E σ : Type} [Field E] (d : Derivation ℤ E E)
  {w : σ → ℕ} {n c : ℕ} {P : MvPolynomial σ E}

def cdiff (P : MvPolynomial σ E) : MvPolynomial σ E :=
  ∑ i ∈ P.support, monomial i (d (P.coeff i))

theorem cdiff_coeff (P : MvPolynomial σ E) (i : σ →₀ ℕ) :
    (cdiff d P).coeff i = d (P.coeff i) := by
  rw [cdiff,coeff_sum]
  by_cases h : i ∈ P.support
  · simp [coeff_monomial,h]
  have hh := not_not.mp (mt (mem_support_iff.mpr) h)
  simp [coeff_monomial,h,hh]

def coeffMap : MvPolynomial σ E →+ MvPolynomial σ E where
  toFun := cdiff d
  map_zero' := by ext;simp [cdiff_coeff]
  map_add' p q := by
    ext i
    change (cdiff d (p+q)).coeff i = (cdiff d p).coeff i+(cdiff d q).coeff i
    rw [cdiff_coeff,cdiff_coeff,cdiff_coeff]
    exact map_add d (p.coeff i) (q.coeff i)

def shift : Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E) :=
  Derivation.mk' (coeffMap d).toIntLinearMap (by
    intro P Q
    change cdiff d (P*Q) = P*cdiff d Q + Q*cdiff d P
    ext i
    change (cdiff d (P*Q)).coeff i = (P*cdiff d Q).coeff i + (Q*cdiff d P).coeff i
    rw [cdiff_coeff,coeff_mul,coeff_mul,mul_comm Q,coeff_mul,map_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by
      rw [d.leibniz,smul_eq_mul,smul_eq_mul,cdiff_coeff,cdiff_coeff,mul_comm (d _)])

theorem shift_coeff (P : MvPolynomial σ E) (i : σ →₀ ℕ) :
    (shift d P).coeff i = d (P.coeff i) := cdiff_coeff d P i

theorem shift_C (c : E) : shift d (C c : MvPolynomial σ E) = C (d c) := by
  ext i
  rw [shift_coeff,coeff_C,coeff_C]
  split_ifs <;> simp

theorem shift_X (i : σ) : shift d (MvPolynomial.X i) = 0 := by
  ext j
  rw [shift_coeff, coeff_X]
  split_ifs <;> simp

theorem shift_cap (h : WeightCap w n P) : WeightCap w n (shift d P) := by
  refine h.via fun i hi => ?_
  rw [mem_support_iff,shift_coeff] at hi
  exact mem_support_iff.mpr (fun hh => hi (by rw [hh,map_zero]))

variable [Fintype σ] (D : MvPolynomial σ E) (v : σ → MvPolynomial σ E)

def dr : Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E) :=
  D • shift d + ∑ i, v i • (pderiv i).restrictScalars ℤ

theorem dr_apply (P : MvPolynomial σ E) :
    dr d D v P = D*shift d P + ∑ i, v i * pderiv i P := by
  simp [dr,smul_eq_mul]

theorem dr_C (c : E) : dr d D v (C c) = D*C (d c) := by
  simp [dr_apply,shift_C]

theorem dr_X (i : σ) : dr d D v (MvPolynomial.X i) = v i := by
  simp [dr_apply,shift_X,pderiv_X,Pi.single_apply,mul_ite]

theorem dr_cap (hD : WeightCap w c D) (hv : ∀ i, WeightCap w (w i+c) (v i))
    (h : WeightCap w n P) : WeightCap w (n+c) (dr d D v P) := by
  rw [dr_apply,mul_comm D]
  refine ((shift_cap d h).mul hD).add (WeightCap.sum fun i _ => ?_)
  rw [mul_comm]
  exact h.pd_mul i (hv i)

theorem dr_eval (x : σ → E) (hx : ∀ i, eval x (v i) = eval x D*d (x i))
    (P : MvPolynomial σ E) :
    eval x (dr d D v P) = eval x D*d (eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [dr_C,eval_mul,eval_C,eval_C]
  | add p q hp hq => rw [map_add,eval_add,eval_add,map_add,hp,hq,mul_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dr_X,eval_add,eval_mul,eval_mul,eval_X,
      hp,eval_mul,eval_X,hx,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring

end FS16Aster71
end
end

/- AsterTaylor71 -/
section
/-! The derivative on the coefficient field differentiates the translated
polynomial stream in the center variable. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Koala73.Protocol
open scoped Classical
variable {E : Type} [Field E] {d : Derivation ℤ E E} {ι : K →+* E} {u : E}

theorem translate_add (ι : K →+* E) (u : E) (p q : Polynomial K) :
    translate ι u (p+q) = translate ι u p + translate ι u q := by
  rw [translate,Polynomial.map_add,map_add];rfl

theorem translate_const (ι : K →+* E) (u : E) (a : K) :
    translate ι u (C a) = C (ι a) := by rw [translate,Polynomial.map_C,taylor_C]

theorem translate_variable (ι : K →+* E) (u : E) :
    translate ι u Polynomial.X = Polynomial.X+C u := by
  rw [translate,Polynomial.map_X,taylor_X]

theorem mono_next {A : Type} [Field A] (a : A) (n : ℕ) :
    monomial (n+1) a = monomial n a * Polynomial.X := by
  rw [←C_mul_X_pow_eq_monomial,pow_succ,←mul_assoc,C_mul_X_pow_eq_monomial]

theorem translated_derivative (hd : ∀ c, d (ι c) = 0) (hu : d u = 1)
    (p : Polynomial K) (i : ℕ) :
    d ((translate ι u p).coeff i) =
      (i+1:E)*(translate ι u p).coeff (i+1) := by
  induction p using Polynomial.induction_on' generalizing i with
  | add p q hp hq =>
    rw [translate_add,coeff_add,coeff_add,map_add,hp,hq,mul_add]
  | monomial n a =>
    induction n generalizing i with
    | zero =>
      rw [←C_mul_X_pow_eq_monomial,pow_zero,mul_one,translate_const]
      cases i <;> simp [hd]
    | succ n ih =>
      rw [mono_next,
        translate_mul,translate_variable,mul_add,coeff_add,coeff_add,coeff_mul_C,
        coeff_mul_C,coeff_mul_X]
      cases i with
      | zero =>
        rw [coeff_mul_X_zero,zero_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,hu]
        simp;ring
      | succ i =>
        rw [coeff_mul_X,map_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,ih,hu]
        push_cast
        ring

theorem advance (d : Derivation ℤ E E) (a z y : E) (i : ℕ)
    (hi : (i+1:E) ≠ 0) (hd : d z = (i+1:E)*y) :
    (i+1:E)⁻¹ * (a*d (a^i*z) - (i:E)*(d a)*(a^i*z)) = a^(i+1)*y := by
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,d.leibniz_pow,nsmul_eq_mul,smul_eq_mul,hd]
  apply mul_left_cancel₀ hi
  rw [←mul_assoc,mul_inv_cancel₀ hi,one_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one,pow_succ,pow_succ]
    ring

end FS16Aster71
end
end

/- AsterBox71 -/
section
/-! Monomial embeddings for two weights with integral decomposition. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical

variable {E σ : Type} [Field E] [Fintype σ] {n a b c l : ℕ}

def inside (S T : σ → ℕ) (a b n : ℕ) (x : σ →₀ ℕ) :=
  Finsupp.weight S x ≤ a*n ∧ Finsupp.weight T x ≤ b*n

structure Box (σ : Type) where
  S : σ → ℕ
  T : σ → ℕ
  a : ℕ
  b : ℕ
  positive : ∀ i, 1 ≤ S i
  first : ∀ i, S i ≤ a
  second : ∀ i, T i ≤ b
  split : ∀ {n x}, inside S T a b (n+1) x →
    ∃ u v, x=u+v ∧ inside S T a b n u ∧ inside S T a b 1 v

namespace Box
variable (p : Box σ)

def mem (n : ℕ) := inside p.S p.T p.a p.b n

abbrev Exps (n : ℕ) := {x : σ →₀ ℕ // p.mem n x}

theorem degree {x : σ →₀ ℕ} (hx : p.mem n x) : x.degree ≤ p.a*n := by
  rw [Finsupp.degree_eq_weight_one]
  refine le_trans ?_ hx.1
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (p.positive i)

instance (p : Box σ) (n : ℕ) : Fintype (p.Exps n) := by
  let f : p.Exps n → ↥(Finsupp.degreeLEFinset σ (p.a*n)) :=
    fun x => ⟨x.val,Finsupp.mem_degreeLEFinset.mpr (p.degree x.property)⟩
  exact Fintype.ofInjective f (fun _ _ h => Subtype.ext (congrArg (fun y => (y.1 : σ →₀ ℕ)) h))

def single (i : σ) : p.Exps 1 :=
  ⟨Finsupp.single i 1,by
    rw [mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul,mul_one,mul_one]
    exact ⟨p.first _,p.second _⟩⟩

def chart (E : Type) [Field E] : Embedding E σ (p.Exps 1) where
  tile := aeval (fun a => monomial a.val 1)
  slot := p.single
  unit := by
    intro i
    rw [aeval_X]
    rfl

theorem tile_var (i : p.Exps 1) : (p.chart E).tile (MvPolynomial.X i) = monomial i.val 1 :=
  by simp [chart]

theorem tile_monomial {x : σ →₀ ℕ} (hx : p.mem n x) (c : E) :
    (p.chart E).lifts (monomial x c) n := by
  induction n generalizing x with
  | zero =>
    have he : x=0 := (Finsupp.degree_eq_zero_iff _).mp
      (Nat.eq_zero_of_le_zero (by simpa using p.degree hx))
    subst x
    exact ⟨C c,by simp,by rw [monomial_zero'];exact (p.chart E).tile.commutes _⟩
  | succ n ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := p.split hx
    obtain ⟨Q,hQ,e⟩ := ih hu
    refine ⟨Q*MvPolynomial.X ⟨v,hv⟩,(totalDegree_mul _ _).trans
      (Nat.add_le_add hQ (totalDegree_X _).le),?_⟩
    rw [map_mul,p.tile_var,e,monomial_mul_monomial,mul_one]

theorem lift {R : MvPolynomial σ E} (hS : WeightCap p.S (p.a*n) R)
    (hT : WeightCap p.T (p.b*n) R) :
    (p.chart E).lifts R n := by
  choose Q hQ e using fun x : ↥R.support => p.tile_monomial (n:=n) (x:=x.val)
    ⟨hS x.val x.property,hT x.val x.property⟩ (R.coeff x.val)
  refine ⟨∑ x, Q x,totalDegree_finsetSum_le fun i _ => hQ i,?_⟩
  rw [map_sum]
  simp_rw [e]
  exact (sum_attach R.support (fun x => monomial x (R.coeff x))).trans (as_sum R).symm

theorem power {R : MvPolynomial σ E} (hS : WeightCap p.S (n*a) R)
    (hT : WeightCap p.T (n*b) R) (ha : l*a ≤ p.a) (hb : l*b ≤ p.b) :
    (p.chart E).lifts (R^l) n := by
  exact p.lift ((hS.pow l).mono (by rw [mul_left_comm, mul_comm n];exact Nat.mul_le_mul_right _ ha))
    ((hT.pow l).mono (by rw [mul_left_comm,mul_comm n];exact Nat.mul_le_mul_right _ hb))

theorem realizes {f : Family} (B : f.Basis) (ι : Koala73.Protocol.K →+* E)
    (u : E) {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
    (ha : l*a ≤ p.a) (hb : l*b ≤ p.b)
    (h₁ : WeightCap p.S a D) (h₂ : WeightCap p.T b D)
    (h₃ : ∀ i < n, WeightCap p.S (i*a+a) (G i))
    (h₄ : ∀ i < n, WeightCap p.T (i*b+b) (G i)) :
    (p.chart E).Realizes D (B.sourceL ι u D G n) (B.sourceR ι u D G n) n l := by
  intro R h hR
  exact p.power (hR _ _ h₁ (B.source_budget ι u h₁ h₃))
    (hR _ _ h₂ (B.source_budget ι u h₂ h₄)) ha hb

end Box
end FS16Aster71
end
end

/- AsterPortion71 -/
section
/-! Packing derivative indices 1,2,3 into bins of capacity divisible by six.
For a graph coordinate with the entire undoubled cost, use doubled bins. -/
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Koala73.Geometry.FS16Halyard71
open scoped Classical

variable {a b c d u v n s t : ℕ}

theorem apportion (h : b+2*c+3*d ≤ 6*(u+v)) :
    ∃ r s t : ℕ, r ≤ b ∧ s ≤ c ∧ t ≤ d ∧ r+2*s+3*t ≤ 6*v ∧
      b-r+2*(c-s)+3*(d-t) ≤ 6*u := by
  induction v generalizing b c d with
  | zero => exact ⟨0,0,0,by omega⟩
  | succ v ih =>
    obtain ⟨r,s,t,hr,hs,ht,h₁,h₂⟩ := portion (n:=u+v) (b:=b) (c:=c) (d:=d) h
    obtain ⟨r',s',t',hr',hs',ht',h₁',h₂'⟩ := ih h₂
    exact ⟨r+r',s+s',t+t',by omega⟩

theorem scalar_bin (hs : 6*v ≤ s)
    (h : a+b+c+d ≤ s*(n+1)) (h' : b+2*c+3*d ≤ 6*v*(n+1)) :
    ∃ q r u t : ℕ, q ≤ a ∧ r ≤ b ∧ u ≤ c ∧ t ≤ d ∧
      q+r+u+t ≤ s ∧ r+2*u+3*t ≤ 6*v ∧
      a-q+(b-r)+(c-u)+(d-t) ≤ s*n ∧
      b-r+2*(c-u)+3*(d-t) ≤ 6*v*n := by
  rw [Nat.mul_succ] at h
  rw [mul_assoc,Nat.mul_succ] at h'
  obtain ⟨r,u,t,hr,hu,ht,h₁,h₂⟩ := apportion h'
  rw [←mul_assoc] at h₂
  have hv := Nat.mul_le_mul_right n hs
  exact ⟨min a (s-r-u-t),r,u,t,by omega⟩

theorem graph_bin (hs : v ≤ s)
    (h : a+b+c+s*d ≤ 2*s*(n+1)) (h' : b+2*c+v*d ≤ 2*v*(n+1)) :
    ∃ q r u t : ℕ, q ≤ a ∧ r ≤ b ∧ u ≤ c ∧ t ≤ d ∧
      q+r+u+s*t ≤ 2*s ∧ r+2*u+v*t ≤ 2*v ∧
      a-q+(b-r)+(c-u)+s*(d-t) ≤ 2*s*n ∧
      b-r+2*(c-u)+v*(d-t) ≤ 2*v*n := by
  rw [Nat.mul_succ] at h h'
  by_cases hd : 2 ≤ d
  · refine ⟨0,0,0,2,?_⟩
    have h₁ : s*(d-2)+2*s = s*d := by
      rw [mul_comm 2,←mul_add,Nat.sub_add_cancel hd]
    have h₂ : v*(d-2)+2*v = v*d := by
      rw [mul_comm 2,←mul_add,Nat.sub_add_cancel hd]
    rw [mul_comm s 2,mul_comm v 2]
    omega
  by_cases hn : n = 0
  · subst n
    exact ⟨a,b,c,d,by simpa using (And.intro h h')⟩
  have hr : 2*v*n + s*d ≤ 2*s*n + v*d := by
    have h₁ := Nat.mul_le_mul_left (s-v) (show d ≤ 2*n by omega)
    rw [Nat.sub_mul, Nat.sub_mul] at h₁
    have h₂ : v*d ≤ s*d := Nat.mul_le_mul_right _ hs
    have h₃ : v*(2*n) ≤ s*(2*n) := Nat.mul_le_mul_right _ hs
    rw [mul_left_comm s 2,mul_left_comm v 2] at h₁ h₃
    rw [mul_assoc,mul_assoc]
    omega
  have hvd : v*d ≤ 2*v*n := by
    rw [mul_assoc,mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hsd : s*d ≤ 2*s*n := by
    rw [mul_assoc,mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  let u := min c v
  let r := min b (2*v-2*u)
  refine ⟨min a (2*s-r-u),r,u,0,?_⟩
  simp only [mul_zero,Nat.sub_zero]
  unfold r u
  omega

end FS16Aster71
end
end

/- AsterTile71 -/
section
/-! The common four-coordinate exponent charts, including the graph
coordinate whose weights are one full undoubled unit. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Koala73.Geometry.FS16Halyard71
open scoped Classical

variable {u v s t n : ℕ} {x : Vec}

def four (u : ℕ) : J → ℕ := ![1,1,1,u]
def three (v : ℕ) : J → ℕ := ![0,1,2,v]

theorem four_fee (u : ℕ) (x : Vec) :
    Finsupp.weight (four u) x = x 0+x 1+x 2+u*x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [J,Fin.sum_univ_succ,four,smul_eq_mul]
  ring

theorem three_fee (v : ℕ) (x : Vec) :
    Finsupp.weight (three v) x = x 1+2*x 2+v*x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [J,Fin.sum_univ_succ,three,smul_eq_mul]
  ring

def can_pack (s t u v : ℕ) : Prop :=
  ∀ {a b c d n : ℕ}, a+b+c+u*d ≤ s*(n+1) → b+2*c+v*d ≤ t*(n+1) →
    ∃ q r j k : ℕ, q ≤ a ∧ r ≤ b ∧ j ≤ c ∧ k ≤ d ∧
      q+r+j+u*k ≤ s ∧ r+2*j+v*k ≤ t ∧
      a-q+(b-r)+(c-j)+u*(d-k) ≤ s*n ∧
      b-r+2*(c-j)+v*(d-k) ≤ t*n

theorem split_fee (h : can_pack s t u v)
    (hx : inside (four u) (three v) s t (n+1) x) :
    ∃ y z, x=y+z ∧ inside (four u) (three v) s t n y ∧
      inside (four u) (three v) s t 1 z := by
  rw [inside,four_fee,three_fee] at hx
  obtain ⟨q,r,j,k,hq,hr,hj,hk,h₁,h₂,h₃,h₄⟩ := h hx.1 hx.2
  refine ⟨vec (x 0-q) (x 1-r) (x 2-j) (x 3-k),vec q r j k,?_,?_,?_⟩
  · ext i
    fin_cases i
    · exact (Nat.sub_add_cancel hq).symm
    · exact (Nat.sub_add_cancel hr).symm
    · exact (Nat.sub_add_cancel hj).symm
    · exact (Nat.sub_add_cancel hk).symm
  · rw [inside,four_fee,three_fee]
    exact ⟨h₃,h₄⟩
  rw [inside,four_fee,three_fee,mul_one,mul_one]
  exact ⟨h₁,h₂⟩

def jetBox (s t u v : ℕ) (h : can_pack s t u v)
    (hu : 0 < u) (hs : u ≤ s) (hv : v ≤ t) (ht : 2 ≤ t) : Box J where
  S := four u
  T := three v
  a := s
  b := t
  positive := by intro i;fin_cases i <;> simp [four] <;> omega
  first := by intro i;fin_cases i <;> simp [four] <;> omega
  second := by intro i;fin_cases i <;> simp [three] <;> omega
  split := split_fee h

def scalarBox (s v : ℕ) (hv : 0 < v) (hs : 6*v ≤ s) :=
  jetBox s (6*v) 1 3 (by
    intro a b c d n h h'
    simp only [one_mul] at h ⊢
    exact scalar_bin hs h h') (by decide) (by omega) (by omega) (by omega)

def graphBox (s v : ℕ) (hv : 0 < v) (hs : v ≤ s) :=
  jetBox (2*s) (2*v) s v (fun h h' => graph_bin hs h h')
    (by omega) (by omega) (by omega) (by omega)

end FS16Aster71
end
end

/- AsterBound71 -/
section
/-! Weighted curve bound for any ambient number of variables. The hypotheses
use only the Taylor recurrence at regular polynomial samples. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] [Fintype σ]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n a c l : ℕ} {r : Rate}
  {T : Finset K} {j : K → σ → E} {B : Box σ}

structure OnCurve (f : Family) (ι : K →+* E) (u : E) (j : K → σ → E)
    (T : Finset K) (B : Box σ) (l n : ℕ)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) : Prop where
  scale : 0 < l
  fresh : ∀ i, nodeAt ι u i ≠ 0
  inside : T ⊆ f.labels
  inj : Set.InjOn j (T : Set K)
  unit : ∀ z ∈ T, eval (j z) D ≠ 0
  motion : ∀ z ∈ T, ∀ i < n, eval (j z) (G i) =
      (eval (j z) D)^i * (translate ι u (f.g z)).coeff i
  first : ∃ a, l*a ≤ B.a ∧ WeightCap B.S a D ∧
    ∀ i < n, WeightCap B.S (i*a+a) (G i)
  second : ∃ c, l*c ≤ B.b ∧ WeightCap B.T c D ∧
    ∀ i < n, WeightCap B.T (i*c+c) (G i)

def leading (B : Box σ) (P : Ideal (MvPolynomial σ E)) :=
  (affineHilbertPolynomial ((B.chart E).pull P)).leadingCoeff

attribute [-instance] Fintype.decidablePiFintype in
theorem OnCurve.cap (h : OnCurve f ι u j T B l n D G)
    (hr : r.Valid b.d) (hn : 2*r.beta ≤ n)
    (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    (hD : φ D ≠ 0) (hm : ∀ c, φ (G 0) ≠ ρ c)
    (hd : dim (RingHom.ker φ) = 1) :
    Cap (volume (RingHom.ker φ) (T.image j)) 1
      (((r.c:ℚ)*leading B (RingHom.ker φ))/l) := by
  obtain ⟨a,ha,h₁,h₃⟩ := h.first
  obtain ⟨c,hc,h₂,h₄⟩ := h.second
  have H : (B.chart E).Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l :=
    B.realizes b ι u ha hc h₁ h₂ h₃ h₄
  have he := (B.chart E).curve hr hn h.scale h.fresh hφ hD hm H
    (((B.chart E).dimension _).trans hd) h.inside h.inj h.unit h.motion
  rw [←Finset.image_image,(B.chart E).volume_eq] at he
  exact he

end FS16Aster71
end
end

/- AsterMotion71 -/
section
/-! Denominator-cleared Taylor recurrence from a polynomial vector field. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable {E σ : Type} [Field E] [Fintype σ] {d : Derivation ℤ E E}
  {w : σ → ℕ} {n c : ℕ} {P : MvPolynomial σ E}

structure Motion (E σ : Type) [Field E] where
  D : MvPolynomial σ E
  R : MvPolynomial σ E
  v : σ → MvPolynomial σ E
  value : σ

namespace Motion
variable (m : Motion E σ)

def step (d : Derivation ℤ E E) (i : ℕ) (P : MvPolynomial σ E) :=
  C (i+1:E)⁻¹ * (dr d m.D m.v P - C (i:E)*(m.R*P))

def flow (d : Derivation ℤ E E) : ℕ → MvPolynomial σ E
  | 0 => MvPolynomial.X m.value
  | i+1 => m.step d i (flow d i)

structure Small (m : Motion E σ) (w : σ → ℕ) (c : ℕ) : Prop where
  denom : WeightCap w c m.D
  rate : WeightCap w c m.R
  velocity : ∀ i, WeightCap w (w i+c) (m.v i)
  start : w m.value ≤ c

theorem Small.flow {m : Motion E σ} (h : m.Small w c) (d : Derivation ℤ E E) (i : ℕ) :
    WeightCap w (i*c+c) (m.flow d i) := by
  induction i with
  | zero =>
    rw [Motion.flow,zero_mul,zero_add]
    exact (WeightCap.var _).mono h.start
  | succ i ih =>
    rw [Motion.flow,step,Nat.succ_mul]
    apply WeightCap.scal
    refine (dr_cap d _ _ h.denom h.velocity ih).sub ?_
    rw [mul_comm m.R]
    exact (ih.mul h.rate).scal _

structure Regular (m : Motion E σ) (d : Derivation ℤ E E) (x : σ → E) : Prop where
  unit : eval x m.D ≠ 0
  rate : eval x m.R = d (eval x m.D)
  velocity : ∀ i, eval x (m.v i) = eval x m.D*d (x i)

theorem Regular.run {m : Motion E σ} {x : σ → E} (h : m.Regular d x)
    (q : ℕ → E) (h0 : x m.value = q 0)
    (hq : ∀ i, d (q i) = (i+1:E)*q (i+1))
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (i : ℕ) (hi : i < n) :
    eval x (m.flow d i) = (eval x m.D)^i * q i := by
  induction i with
  | zero => rw [flow,eval_X,h0,pow_zero,one_mul]
  | succ i ih =>
    rw [flow,step,eval_mul,eval_C,eval_sub,dr_eval _ _ _ _ h.velocity,eval_mul,eval_C,
      eval_mul,h.rate,ih (by omega),←mul_assoc (i:E)]
    exact advance d _ _ _ i (hc i hi) (hq i)

variable {f : Family} {ι : K →+* E} {u : E} {j : K → σ → E}
  {T : Finset K} {B : Box σ} {a l : ℕ}

theorem sample_stream (h : ∀ z ∈ T, m.Regular d (j z))
    (h₀ : ∀ z ∈ T, j z m.value = (translate ι u (f.g z)).coeff 0)
    (hd : ∀ c, d (ι c) = 0) (hu : d u = 1)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (z : K) (hz : z ∈ T) (i : ℕ) (hi : i < n) :
    eval (j z) (m.flow d i) =
      (eval (j z) m.D)^i * (translate ι u (f.g z)).coeff i :=
  (h z hz).run (fun i => (translate ι u (f.g z)).coeff i)
    (h₀ z hz) (translated_derivative hd hu (f.g z)) hc i hi

theorem onCurve (h : ∀ z ∈ T, m.Regular d (j z))
    (h₀ : ∀ z ∈ T, j z m.value = (translate ι u (f.g z)).coeff 0)
    (hd : ∀ c, d (ι c) = 0) (hu : d u = 1)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (ht : T ⊆ f.labels)
    (hj : Set.InjOn j (T : Set K)) (hl : 0 < l)
    (h₁ : m.Small B.S a) (h₂ : m.Small B.T c)
    (ha : l*a ≤ B.a) (hb : l*c ≤ B.b) :
    OnCurve f ι u j T B l n m.D (m.flow d) :=
  ⟨hl,hf,ht,hj,fun z hz => (h z hz).unit,m.sample_stream h h₀ hd hu hc,
    ⟨a,ha,h₁.denom,fun i _ => h₁.flow d i⟩,
    ⟨c,hb,h₂.denom,fun i _ => h₂.flow d i⟩⟩

end Motion
end FS16Aster71
end
end

/- AsterImplicit71 -/
section
/-! On a hypersurface Q with nonzero derivative in one chosen coordinate,
implicit differentiation realizes its Taylor trajectory at weight growth
twice the weight of the partial plus the shift speed. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical

variable {E σ : Type} [Field E] [Fintype σ] {w : σ → ℕ} {n t c : ℕ}
  {Q : MvPolynomial σ E} {x : σ → E} {i : σ}

namespace Implicit
variable (d : Derivation ℤ E E) (nextJet : σ → MvPolynomial σ E)
  (Q : MvPolynomial σ E) (i : σ)

def W (j : σ) :=
  pderiv i Q * nextJet j - if j = i then dr d 1 nextJet Q else 0

def delta := dr d (pderiv i Q) (W d nextJet Q i)

def motion (head : σ) : Motion E σ where
  D := pderiv i Q * pderiv i Q
  R := delta d nextJet Q i (pderiv i Q) + delta d nextJet Q i (pderiv i Q)
  v := fun j => pderiv i Q * W d nextJet Q i j
  value := head

theorem delta_formula (P : MvPolynomial σ E) :
    delta d nextJet Q i P = pderiv i Q * dr d 1 nextJet P - dr d 1 nextJet Q * pderiv i P := by
  rw [delta,dr_apply,dr_apply d 1 nextJet P,one_mul,mul_add,mul_sum]
  simp only [W,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
    mem_univ,if_true,mul_assoc]
  ring

theorem delta_Q : delta d nextJet Q i Q = 0 := by
  rw [delta_formula,mul_comm,sub_self]

theorem weight_W (hY : ∀ j, WeightCap w (w j+t) (nextJet j))
    (hQ : WeightCap w n Q) (j : σ) :
    WeightCap w (w j+(n-w i+t)) (W d nextJet Q i j) := by
  apply WeightCap.sub ((hQ.pd i |>.mul (hY j)).mono (by omega))
  split
  · subst j
    exact (dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) hY hQ).mono (by omega)
  exact WeightCap.zero

theorem weight_delta (hY : ∀ j, WeightCap w (w j+t) (nextJet j))
    (hQ : WeightCap w n Q) {P : MvPolynomial σ E} (hP : WeightCap w c P) :
    WeightCap w (c+(n-w i+t)) (delta d nextJet Q i P) :=
  dr_cap d _ _ ((hQ.pd i).mono (by omega)) (weight_W d nextJet Q i hY hQ) hP

theorem small (head : σ) (hY : ∀ j, WeightCap w (w j+t) (nextJet j))
    (hQ : WeightCap w n Q) (hh : w head ≤ c) (hc : 2*(n-w i)+t ≤ c) :
    (motion d nextJet Q i head).Small w c := by
  have h := hQ.pd i
  have hk := (weight_delta d nextJet Q i hY hQ h).mono (show _ ≤ c by omega)
  exact ⟨(h.mul h).mono (by omega),hk.add hk,fun j =>
    (h.mul (weight_W d nextJet Q i hY hQ j)).mono (by omega),hh⟩

theorem correction (x : σ → E) (hY : ∀ j, j ≠ i → eval x (nextJet j) = d (x j))
    (hQ : eval x Q = 0) :
    eval x (dr d 1 nextJet Q) = (eval x (nextJet i)-d (x i))*eval x (pderiv i Q) := by
  let V : σ → MvPolynomial σ E :=
    fun j => nextJet j - if j=i then C (eval x (nextJet i)-d (x i)) else 0
  have hh (j : σ) : eval x (V j) = eval x (1: MvPolynomial σ E)*d (x j) := by
    by_cases e : j=i
    · simp [V,e]
    simp [V,e,hY j e]
  have h := dr_eval d _ _ x hh Q
  rw [hQ,map_zero,mul_zero,dr_apply] at h
  simp only [V,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,if_true] at h
  rw [dr_apply]
  rw [←add_sub_assoc,map_sub,eval_mul,eval_C] at h
  exact sub_eq_zero.mp h

theorem regular (head : σ) (x : σ → E)
    (hY : ∀ j, j ≠ i → eval x (nextJet j) = d (x j))
    (hQ : eval x Q = 0) (hu : eval x (pderiv i Q) ≠ 0) :
    (motion d nextJet Q i head).Regular d x := by
  have hW (j : σ) : eval x (W d nextJet Q i j) = eval x (pderiv i Q)*d (x j) := by
    by_cases e : j=i
    · subst j
      rw [W,if_pos rfl,eval_sub,eval_mul,correction d nextJet Q i x hY hQ]
      ring
    rw [W,if_neg e,sub_zero,eval_mul,hY j e]
  refine ⟨?_,?_,?_⟩
  · simpa only [motion,eval_mul] using mul_ne_zero hu hu
  · simp only [motion,delta,eval_add,dr_eval d _ _ x hW,eval_mul,Derivation.leibniz,smul_eq_mul]
  intro j
  simp only [motion,eval_mul,hW,mul_assoc]

end Implicit
end FS16Aster71
end
end

/- AsterTrim71 -/
section
/-! A velocity for an implicit equation involving only the lower jets.
Unused coordinates are set to zero internally, and never enter any
coefficient of the Taylor trajectory. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n t c : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i j : Coord}

def active (Q : MvPolynomial Coord E) (i : Coord) : Prop :=
  ∀ j ∈ Q.vars, j ≤ i

def mask (i j : Coord) := if j ≤ i then 0 else 1

def freeze (i : Coord) (x : Coord → E) (j : Coord) := if j ≤ i then x j else 0

def after (i j : Coord) : MvPolynomial Coord E :=
  if h : j < i then MvPolynomial.X ⟨j.val+1,by omega⟩ else 0

theorem kept_iff : WeightCap (mask i) 0 Q ↔ active Q i := by
  constructor
  · intro h j hj
    obtain ⟨a,ha,hj⟩ := coord_term hj
    obtain ⟨u,rfl⟩ := lower_term hj
    have hh := h _ ha
    rw [map_add,Finsupp.weight_single,one_smul,mask] at hh
    split at hh <;> omega
  intro h a ha
  rw [Finsupp.weight_eq_sum]
  have he (j : Coord) : a j • mask i j = 0 := by
    by_cases hj : a j = 0
    · simp [hj]
    have h' := h _ ((mem_vars_iff_mem_support j).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hj⟩)
    simp [mask,h']
  exact (sum_eq_zero fun j _ => he j).le

theorem kept_value (h : WeightCap (mask i) 0 Q) (x : Coord → E) :
    eval (freeze i x) Q = eval x Q := by
  apply hom_congr_vars _ _ rfl
  · ext a;simp
  intro j hj _
  rw [eval_X,eval_X,freeze,ite_eq_left (kept_iff.mp h j hj)]

theorem active_pd (h : active Q i) : active (pderiv j Q) i :=
  kept_iff.mp ((kept_iff.mpr h).pd j |>.mono (by omega))

theorem mask_after (i j : Coord) : WeightCap (mask i) (mask i j+0) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · rename_i h
    exact (WeightCap.var _).mono (by
      simp only [mask,ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from h),Nat.zero_le])
  exact WeightCap.zero

theorem small_mask (h : active Q i) :
    (Implicit.motion d (after i) Q i 0).Small (mask i) 0 :=
  Implicit.small _ _ _ _ _ (mask_after i) (kept_iff.mpr h) (by simp [mask]) (by simp)

theorem flow_value (h : active Q i) (d : Derivation ℤ E E) (x : Coord → E) (n : ℕ) :
    eval (freeze i x) ((Implicit.motion d (after i) Q i 0).flow d n) =
    eval x ((Implicit.motion d (after i) Q i 0).flow d n) :=
  kept_value (by simpa using (small_mask (d:=d) h).flow d n) x

def Aligned (d : Derivation ℤ E E) (x : Coord → E) (i : Coord) : Prop :=
  ∀ j : Coord, ∀ h : j < i, d (x j) = x ⟨j.val+1,by omega⟩

theorem Aligned.sub (h : Aligned d x i) (hj : j ≤ i) : Aligned d x j :=
  fun _ h' => h _ (h'.trans_le hj)

theorem Aligned.trimmed (h : Aligned d x i) (j : Coord) (hj : j ≠ i) :
    eval (freeze i x) (after i j) = d (freeze i x j) := by
  unfold after
  split
  · rename_i hj'
    rw [eval_X,freeze,freeze,ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from hj'),
      ite_eq_left hj'.le,h _ hj']
  rw [map_zero,freeze,ite_eq_right (by omega),map_zero]

theorem Aligned.regular (ha : Aligned d x i) (h : active Q i)
    (hQ : eval x Q = 0) (hA : eval x (pderiv i Q) ≠ 0) :
    (Implicit.motion d (after i) Q i 0).Regular d (freeze i x) :=
  Implicit.regular d _ _ _ _ _ ha.trimmed
    ((kept_value (kept_iff.mpr h) _).trans hQ)
    (by rwa [kept_value (kept_iff.mpr (active_pd h))])

end FS16Aster71
end
end

/- AsterPower71 -/
section
/-! Powers remove all rounding from the ratio of the two monomial
weights. The colon calculation is in the original coordinate ring. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

omit [Finite σ] in
theorem colon_span_power (hp : P.IsPrime) (hg : g ∉ P) (n : ℕ) :
    (P ⊔ Ideal.span {g^(n+1)}).colon {g} = P ⊔ Ideal.span {g^n} := by
  ext f
  rw [Submodule.mem_colon_singleton,smul_eq_mul]
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
    have h : (f-g^n*a)*g ∈ P := by
      rw [sub_mul,←he,pow_succ,mul_right_comm (g^n) g a,add_sub_cancel_right]
      exact hu
    exact Submodule.mem_sup.mpr ⟨_,(hp.mem_or_mem h).resolve_right hg,
      _,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
  intro h
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [add_mul]
  exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ hu)
    (Ideal.mem_span_singleton.mpr ⟨a,by rw [pow_succ,mul_right_comm]⟩)

omit [Finite σ] in
theorem span_sup_power (P : Ideal (MvPolynomial σ E)) (g : MvPolynomial σ E) (n : ℕ) :
    P ⊔ Ideal.span {g^(n+1)} ⊔ Ideal.span {g} = P ⊔ Ideal.span {g} := by
  rw [sup_assoc,sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_span_singleton.mpr (dvd_pow_self g (by omega)))))]

theorem coeff_power (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P) (n : ℕ) :
    n*coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ coeff B (P ⊔ Ideal.span {g^n}) (d-1) := by
  have he (m : ℕ) : dim (P ⊔ Ideal.span {g^m}) ≤ d-1 :=
    (cut_drop hp (fun h => hg (hp.mem_of_pow_mem _ h))).trans_eq (by rw [hd])
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact coeff_nonneg (he _)
  | succ n ih =>
    have h := coeff_step (B:=B) (he (n+1)) g
    rw [colon_span_power hp hg,span_sup_power] at h
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (add_le_add_right ih _).trans h

def Allowed (B : Embedding E σ τ) (g : MvPolynomial σ E) (c : ℚ) :=
  ∃ n l : ℕ, 0 < n ∧ B.lifts (g^n) l ∧ (l:ℚ) ≤ n*c

theorem coeff_allowed (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P)
    (h : Allowed B g c) :
    coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ c*d*coeff B P d := by
  obtain ⟨n,l,hn,hl,h⟩ := h
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℚ) by positivity)
  have hk := coeff_principal hp hd (g:=g^n) (fun h => hg (hp.mem_of_pow_mem _ h)) hl
  rw [←mul_assoc,←mul_assoc]
  exact (coeff_power hp hd hg n).trans (hk.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (coeff_nonneg hd.le)))

theorem RateCap.cut (h : RateCap B I T u w (d-1) b) (hb : 0 ≤ b) (hd : 1 < d)
    (hP : I ≤ P) (hp : P.IsPrime) (he : dim P = d)
    (hg : g ∉ P) (hl : Allowed B g c)
    (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z)) :
    Cap (load P T u (fun z => w z * v z)) d (b*c*coeff B P d) := by
  refine load_cut hv (by omega) (h.bound hb (by omega)
    (hP.trans le_sup_left) ((cut_drop hp hg).trans_eq (by rw [he])) le_rfl) ?_
  exact (mul_le_mul_of_nonneg_left (coeff_allowed hp he hg hl) hb).trans_eq (by ring)

end FS16Aster71
end
end

/- AsterIncident71 -/
section
/-! Restriction to incident points, and a single point estimate that
does not assume any unramifiedness of the sample. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

def incident (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E) :=
  T.filter fun z => u z ∈ zeroLocus E P

omit [Finite σ] in
theorem mem_incident {z : J} :
    z ∈ incident P T u ↔ z ∈ T ∧ u z ∈ zeroLocus E P := mem_filter

omit [Finite σ] in
theorem incident_sub : incident P T u ⊆ T := filter_subset _ _

omit [Finite σ] in
theorem incident_eval {z : J} (h : z ∈ incident P T u) (hg : g ∈ P) :
    eval (u z) g = 0 := by
  rw [←aeval_eq_eval]
  exact (mem_incident.mp h).2 g hg

omit [Finite σ] in
theorem load_incident (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (w : J → ℕ) :
    load P (incident P T u) u w = load P T u w := by
  funext n
  apply sum_subset incident_sub
  intro z hz h
  rw [localSize_off _ _ n (fun h' => h (mem_incident.mpr ⟨hz,h'⟩)),mul_zero]

omit [Finite σ] in
theorem load_sub (S : Finset J) (h : S ⊆ T) :
    ∀ n, load P S u w n ≤ load P T u w n := fun _ => sum_le_sum_of_subset h

theorem RateCap.sub (h : RateCap B I T u w d b) {S : Finset J} (hs : S ⊆ T) :
    RateCap B I S u w d b := by
  intro P hi hp hd
  exact cap_mono (h P hi hp hd) (load_sub S hs) le_rfl

theorem RateCap.mono (h : RateCap B I T u w d b) (hb : b ≤ c) :
    RateCap B I T u w d c := by
  intro P hi hp hd
  exact cap_mono (h P hi hp hd) (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))

theorem load_upper (hd : dim P = d) (hb : (∑ z ∈ T, w z:ℕ) ≤ b) :
    Cap (load P T u w) d (b*coeff B P d) := by
  have h := load_hilbert (B.pull P) T (B.image ∘ u) w
  have h' : (affineHilbertPolynomial (B.pull P)).natDegree = d :=
    (B.dimension P).trans hd
  rw [B.dimension P,hd,Polynomial.leadingCoeff,h'] at h
  refine cap_mono h (fun n => ?_) (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))
  rw [load,load]
  simp only [Function.comp_apply,B.local_eq,le_refl]

theorem load_unit (hd : dim P = d) (hb : (T.card:ℚ) ≤ b) :
    Cap (load P T u (fun _ => 1)) d (b*coeff B P d) :=
  load_upper hd (by simpa using hb)

omit [Finite σ] in
theorem prime_map (hp : P.IsPrime) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial σ E →+* F), P = RingHom.ker φ := by
  let _ := hp
  let R := MvPolynomial σ E ⧸ P
  let F := FractionRing R
  let ρ := algebraMap R F
  refine ⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_⟩
  ext g
  rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective R F),
    Ideal.Quotient.eq_zero_iff_mem]

end FS16Aster71
end
end

end
