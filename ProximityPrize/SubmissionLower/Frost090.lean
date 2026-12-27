-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Frost089
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewShort71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
def ShortEq (k : Type) [Field k] [Algebra (Polynomial k) E]
    (R : MvPolynomial Coord E) : Prop :=
  ∃ (S : MvPolynomial Coord (Polynomial k)) (N g : ℕ),
    Sheet Fin.val N g S ∧ g + N*106531 < 2130706433 ∧
    R = MvPolynomial.map (algebraMap (Polynomial k) E) S
def ChartBound (k : Type) [Field k] [Algebra (Polynomial k) E]
    (D : Ideal (MvPolynomial Coord E)) (R : MvPolynomial Coord E) (m : ℕ) : Prop :=
  ∀ G : Ideal (MvPolynomial Coord E), G.IsPrime → G ≤ D →
    (∀ S ∈ D, ShortEq k S → S ∈ G) → R ∈ G → dim G ≤ m+1
theorem chart_three (h : R ∈ D) (hR : ShortEq k R) (hr : R ≠ 0) :
    ChartBound k D S 1 := fun _ hg _ h' _ => prime_first hg hr (h' _ h hR)
theorem chart_two {T : MvPolynomial Coord E} (h : R ∈ D)
    (hR : ShortEq k R) (hr : Prime R) (hs : S ∉ Ideal.span {R}) (hS : S ∈ D)
    (h' : ShortEq k S ∨ S = T) :
    ChartBound k D T 0 := by
  intro G _ _ hh ht
  refine prime_second hr (hh _ h hR) hs ?_
  rcases h' with h'|rfl
  · exact hh _ hS h'
  · exact ht
variable [Algebra k F] [Algebra E H]
theorem OldPoint.extend (h : OldPoint k φ δ₀ P Q) (hf : Fresh k F E H)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hR : R ∈ RingHom.ker φ) (hr : ShortEq k R) :
    R ∈ RingHom.ker (newPoint E H P Q).toRingHom := by
  obtain ⟨S,N',g',hs,hn,rfl⟩ := hr
  refine h.lift hf S hs hR ?_
  intro i hi
  have hh := (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr
    (hchar i (by omega))
  rwa [map_add,map_natCast,map_one] at hh
end Dew71
end
end

/- AtlasDewScalarRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable [Algebra k F] [Infinite E]
theorem Reconstruction.scalar_rank
    (g : Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hgap : r.x ≤ 2*f.gap) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hW : (scalarMotion d R).Small W s) (hw : ∀ j,j ≠ 0 → 1 ≤ W j) (hs : 0 < s)
    (hR : R ∈ RingHom.ker φ) (hR' : ShortEq k R)
    (hcut : ChartBound k (RingHom.ker φ)
      ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) m)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((65000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  let H := FractionRing (Polynomial F)
  letI := (freshMap k E F H).toAlgebra
  have h : Fresh k F E H := fun p => freshMap_apply p
  obtain ⟨δ,hδ⟩ := natural_exists F H
  let θ := newPoint E H g.num g.den
  have hp : 0 < n := by omega
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,hd.constant]
  have ho := g.old hd hc hι hf hp hgap
  have hker := ho.specialize h
  have hgen : ∀ S ∈ RingHom.ker φ,ShortEq k S → S ∈ RingHom.ker θ.toRingHom :=
    fun _ => ho.extend h hchar
  have hsep : φ (MvPolynomial.pderiv 2 R) ≠ 0 := by
    have h0 : φ (MvPolynomial.pderiv 2 R * MvPolynomial.pderiv 2 R) ≠ 0 := g.orbit.denom
    rw [map_mul] at h0
    exact left_ne_zero_of_mul h0
  have hor := ho.orbit h hd hδ (hgen _ hR hR') hsep
  have hθ : θ (MvPolynomial.X (scalarMotion d R).value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den := by
    change newPoint E H _ _ (MvPolynomial.X 0) = _
    rw [newPoint_var]
    change newJet H g.num g.den 0 = _
    rw [newJet,rawJet,pow_one]
  have hQ : algebraMap (Polynomial F) H g.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h',eval_zero])
  have hg := g.continued h hc hi hd hδ hf hp
    (fun i hi' => hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
  apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end Dew71
end
end

/- AtlasDewLength71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
def slot (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :=
  (J.restrictScalars E).map (Ideal.Quotient.mkₐ E (I ⊔ thick x (n+1))).toLinearMap
def jetLength (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :=
  Module.finrank E (slot I J x n)
theorem slot_mem (g : MvPolynomial σ E) (hg : g ∈ J) :
    Ideal.Quotient.mk (I ⊔ thick x (n+1)) g ∈ slot I J x n :=
  Submodule.mem_map.mpr ⟨g,hg,rfl⟩
theorem split_jet (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize I x n = localSize (I ⊔ J) x n + jetLength I J x n := by
  let h : I ⊔ thick x (n+1) ≤ I ⊔ J ⊔ thick x (n+1) :=
    sup_le_sup_right le_sup_left _
  let f := (Ideal.Quotient.factorₐ E h).toLinearMap
  have he : LinearMap.ker f = slot I J x n := by
    ext y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (I ⊔ J ⊔ thick x (n+1)) p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,sup_right_comm I J]
    constructor
    · intro hp
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
      rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add]
      exact slot_mem _ hb
    · intro hp
      obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp hp
      change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ p at he
      have hh := Ideal.Quotient.eq.mp he.symm
      exact Submodule.mem_sup.mpr ⟨_,hh,_,ha,sub_add_cancel _ _⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective h),finrank_top,he] at hr
  exact hr.symm
theorem jet_le (h : I ≤ A) (hh : A ≤ I ⊔ J) :
    localSize I x n = localSize A x n + jetLength I J x n - jetLength A J x n := by
  have hi : A ⊔ J = I ⊔ J :=
    le_antisymm (sup_le hh le_sup_right) (sup_le_sup_right h _)
  have h1 := split_jet I J x n
  have h2 := split_jet A J x n
  rw [hi] at h2
  omega
end Dew71
end
end

/- AtlasDewSlot71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
end Dew71
end
end

/- AtlasDewParameters71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
end Dew71
end
end

/- AtlasDewSpot71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
end Dew71
end
end

/- AtlasDewSpotCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
end Dew71
end
end

/- AtlasDewReduced71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
end Dew71
end
end

/- AtlasDewReducedBy71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
end Dew71
end
end

/- AtlasDewSmaller71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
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
end Dew71
end
end

/- AtlasDewDensity71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
def Covered (P : Ideal (MvPolynomial σ E)) (T : Finset ι) (u : ι → σ → E)
    (F : ℕ → ℕ) : Prop :=
  ∃ l : ℕ,∀ t n : ℕ,10*t+l ≤ n →
    ∃ (J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E)),
      ¬ J ≤ P ∧ FiniteDimensional E V ∧ Module.finrank E V ≤ F n ∧ Separates P J V T u t
theorem Covered.mass {F : ℕ → ℕ} (h : Covered P T u F)
    (hp : P.IsPrime) (hd : dim P = d) (hd' : 0 < d)
    (hs : ∀ z ∈ T,∃ t,ReducedBy P (u z) d t)
    (hF : Cap F d a) (hb : a*((10*d+1:ℕ):ℚ)^d < b*(d.factorial:ℚ)) :
    Cap (load P T u (fun _ => 1)) d b := by
  obtain ⟨l,hl⟩ := h
  let r := 10*d+1
  let c : ℚ := b*(d.factorial:ℚ)/(r:ℚ)^d
  have hr : 0 < r := Nat.succ_pos _
  have hc : a < c := (lt_div_iff₀ (by positivity : 0 < (r:ℚ)^d)).mpr hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hF.strict hc)
  choose! m hm using hs
  let L := T.sup m
  let q := 10*L+l+N+1
  have hq : 0 < q := Nat.succ_pos _
  have hq' : N ≤ r*q := (show N ≤ q by unfold q;omega).trans (Nat.le_mul_of_pos_left _ hr)
  have hq'' : 10*(L+d*q)+l ≤ r*q := by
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
end Dew71
end
end

/- AtlasDewCoordinates71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
def offset (x : σ → E) (i : σ) := MvPolynomial.X i - C (x i)
theorem offset_mem (x : σ → E) (i : σ) : offset x i ∈ thick x 1 := by
  rw [thick_one]
  simp [offset]
theorem point_le (h : ∀ i,offset x i ∈ A) : thick x 1 ≤ A := by
  have he (p : MvPolynomial σ E) : p - C (eval x p) ∈ A := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add,map_add,add_sub_add_comm]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul,eval_X,map_mul,show p*MvPolynomial.X i-C (eval x p)*C (x i) =
        (p-C (eval x p))*MvPolynomial.X i + C (eval x p)*offset x i by unfold offset;ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (h i))
  intro p hp
  rw [thick_one,aeval_eq_eval] at hp
  simpa [hp] using he p
theorem linear_point (j : σ) (h : ∀ i,i ≠ j → offset x i ∈ A)
    (h₂ : (thick x 1)^2 ≤ A) (p : MvPolynomial σ E) :
    p-C (eval x p)-C (eval x (pderiv j p))*offset x j ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm,
      add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hx : offset x j * offset x i ∈ A := by
      apply h₂
      rw [sq]
      exact Ideal.mul_mem_mul (offset_mem _ _) (offset_mem _ _)
    have h' : (p-C (eval x p))*MvPolynomial.X i -
        C (eval x (pderiv j p))*C (x i)*offset x j ∈ A := by
      have hh := Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X i) _ hp)
        (Ideal.mul_mem_left _ (C (eval x (pderiv j p))) hx)
      convert hh using 1
      unfold offset
      ring
    rw [map_mul,eval_X,map_mul,pderiv_mul]
    by_cases hi : i = j
    · subst i
      simpa only [pderiv_X_self,mul_one,map_add,map_mul,eval_X,
        add_mul,sub_mul] using (show
        p*MvPolynomial.X j-C (eval x p)*C (x j)-
          (C (eval x (pderiv j p))*C (x j)+C (eval x p))*offset x j ∈ A by
          convert h' using 1;unfold offset;ring)
    · rw [pderiv_X_of_ne hi,mul_zero,add_zero,map_mul,eval_X,map_mul]
      convert Ideal.add_mem _ h' (Ideal.mul_mem_left _ (C (eval x p)) (h i hi)) using 1
      unfold offset
      ring
end Dew71
end
end

/- AtlasDewForms71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
def forms (V : Submodule E (MvPolynomial σ E)) := Ideal.span (↑V : Set (MvPolynomial σ E))
theorem forms_mem (h : g ∈ V) : g ∈ forms V := Ideal.subset_span h
theorem forms_le : forms V ≤ J ↔ V ≤ J.restrictScalars E :=
  Ideal.span_le
theorem forms_mono (h : V ≤ W) : forms V ≤ forms W :=
  forms_le.mpr fun _ hv => forms_mem (h hv)
theorem forms_mul (V W : Submodule E (MvPolynomial σ E)) :
    forms (V*W) = forms V * forms W := by
  refine le_antisymm (forms_le.mpr ?_) ?_
  · intro p hp
    change p ∈ forms V * forms W
    exact Submodule.mul_induction_on hp
      (fun a ha b hb => Ideal.mul_mem_mul (forms_mem ha) (forms_mem hb))
      (fun a b ha hb => Ideal.add_mem _ ha hb)
  · change Submodule.span (MvPolynomial σ E) (↑V : Set (MvPolynomial σ E)) *
      Submodule.span (MvPolynomial σ E) (↑W : Set (MvPolynomial σ E)) ≤ _
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact forms_mem (Submodule.mul_mem_mul ha hb)
theorem forms_pow (V : Submodule E (MvPolynomial σ E)) (n : ℕ) :
    forms (V^n) = forms V ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top]
    exact (Ideal.eq_top_iff_one _).mpr (forms_mem (Submodule.one_le.mp le_rfl))
  | succ n ih => rw [pow_succ,pow_succ,forms_mul,ih]
theorem forms_lift (x : σ → E) (h : g ∈ forms V) :
    ∃ v ∈ V,g-v ∈ thick x 1 * forms V := by
  induction h using Submodule.span_induction with
  | mem p hp => exact ⟨p,hp,by simp⟩
  | zero => exact ⟨0,zero_mem _,by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨a,ha,hpa⟩ := hp
    obtain ⟨b,hb,hqb⟩ := hq
    exact ⟨a+b,add_mem ha hb,by rw [add_sub_add_comm];exact add_mem hpa hqb⟩
  | smul r p hp ih =>
    obtain ⟨a,ha,he⟩ := ih
    refine ⟨eval x r • a,V.smul_mem _ ha,?_⟩
    have hr : r-C (eval x r) ∈ thick x 1 := by rw [thick_one,aeval_eq_eval];simp
    rw [smul_eq_mul,Algebra.smul_def,MvPolynomial.algebraMap_eq,
      show r*p-C (eval x r)*a=(r-C (eval x r))*p+C (eval x r)*(p-a) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hr hp) (Ideal.mul_mem_left _ _ he)
end Dew71
end
end

/- AtlasDewApprox71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {A' B' C' : Ideal (MvPolynomial σ E)}
structure LocalGen (P D A J : Ideal (MvPolynomial σ E)) : Prop where
  first : A ≤ P ⊔ J ⊔ D*A
  sub : J ≤ P ⊔ A
theorem below_mul (h : J ≤ P ⊔ A) (D : Ideal (MvPolynomial σ E)) :
    D*J ≤ P ⊔ D*A := by
  have hh := Ideal.mul_mono (le_refl D) h
  rw [Ideal.mul_sup] at hh
  exact hh.trans (sup_le_sup Ideal.mul_le_right le_rfl)
theorem LocalGen.refl (P D A : Ideal (MvPolynomial σ E)) : LocalGen P D A A :=
  ⟨le_sup_right.trans le_sup_left,le_sup_right⟩
theorem LocalGen.trans (h : LocalGen P D A' B') (g : LocalGen P D B' C') :
    LocalGen P D A' C' := by
  refine ⟨h.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left)
    (g.first.trans (sup_le le_sup_left ?_))) le_sup_right),
    g.sub.trans (sup_le le_sup_left h.sub)⟩
  exact (below_mul h.sub D).trans (sup_le_sup le_sup_left le_rfl)
theorem LocalGen.left (h : LocalGen P D A' B') (I : Ideal (MvPolynomial σ E)) :
    LocalGen P D (I*A') (I*B') := by
  have hh := Ideal.mul_mono (le_refl I) h.first
  rw [Ideal.mul_sup,Ideal.mul_sup,mul_left_comm I D] at hh
  exact ⟨hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right le_rfl) le_rfl),
    below_mul h.sub I⟩
theorem LocalGen.right (h : LocalGen P D A' B') (I : Ideal (MvPolynomial σ E)) :
    LocalGen P D (A'*I) (B'*I) := by
  rw [mul_comm _ I,mul_comm _ I]
  exact h.left I
theorem LocalGen.mul (h : LocalGen P D A' B') (g : LocalGen P D I J) :
    LocalGen P D (A'*I) (B'*J) :=
  (h.right _).trans (g.left _)
theorem LocalGen.pow (h : LocalGen P D A' B') (r : ℕ) :
    LocalGen P D (A'^r) (B'^r) := by
  induction r with
  | zero => rw [pow_zero,pow_zero];exact LocalGen.refl ..
  | succ r ih => rw [pow_succ,pow_succ];exact ih.mul h
theorem LocalGen.layer (h : LocalGen P D (D*J^(l+1)) (A*J^l))
    (hn : l ≤ n) (r : ℕ) :
    LocalGen P D (D^r * J^(n+r)) (A^r * J^n) := by
  induction r with
  | zero => simp;exact LocalGen.refl ..
  | succ r ih =>
    have hr := h.right (D^r*J^(n+r-l))
    have e₁ : D*J^(l+1)*(D^r*J^(n+r-l)) = D^(r+1)*J^(n+r.succ) := by
      rw [mul_mul_mul_comm,←pow_succ',←pow_add,show l+1+(n+r-l)=n+r.succ by omega]
    have e₂ : A*J^l*(D^r*J^(n+r-l)) = A*(D^r*J^(n+r)) := by
      rw [mul_mul_mul_comm,←pow_add,show l+(n+r-l)=n+r by omega,mul_assoc]
    rw [e₁,e₂] at hr
    rw [pow_succ' A,mul_assoc A]
    exact hr.trans (ih.left A)
theorem LocalGen.lift (h : LocalGen P (thick x 1) A (forms W)) (hg : g ∈ A) :
    ∃ v ∈ W, g-v ∈ P ⊔ thick x 1 * A := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (h.first hg)
  obtain ⟨p,hp,u,hu,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨v,hv,he⟩ := forms_lift x hu
  refine ⟨v,hv,?_⟩
  rw [show p+u+b-v=p+(u-v)+b by ring]
  exact add_mem (add_mem (Ideal.mem_sup_left hp) (below_mul h.sub _ he))
    (Ideal.mem_sup_right hb)
end Dew71
end
end

/- AtlasDewLayer71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
theorem below_product (h : I ≤ P ⊔ A') (h' : J ≤ P ⊔ B') :
    I * J ≤ P ⊔ A'*B' := by
  refine (below_mul h' _).trans (sup_le le_sup_left ?_)
  rw [mul_comm I,mul_comm A']
  exact below_mul h _
theorem below_power (h : I ≤ P ⊔ A') (r : ℕ) : I^r ≤ P ⊔ A'^r := by
  induction r with
  | zero => rw [pow_zero,pow_zero];exact le_sup_right
  | succ r ih => rw [pow_succ,pow_succ];exact below_product ih h
structure Layered (P : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (T : Finset ι) (u : ι → σ → E) (z : ι) (l : ℕ)
    (U B : Submodule E (MvPolynomial σ E)) : Prop where
  small : U ≤ V
  large : B ≤ V^155610
  point : LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)
  block : LocalGen P (thick (u z) 1) (forms V^155610) (forms B)
  rest : ∀ y ∈ T,y ≠ z → forms B ≤ lands P (forms V^155610) (u y) 17290
variable (h : Layered P V T u z l U B)
include h
theorem Layered.approx (hn : l + i + 155610*k ≤ n) :
    LocalGen P (thick (u z) 1) (thick (u z) 1 ^ i * forms V^n)
      (forms (U^i * V^(n-i-155610*k) * B^k)) := by
  have hh := (h.point.layer (n:=n-i-155610*k) (by omega) i).mul (h.block.pow k)
  rw [←pow_mul,mul_assoc,←pow_add,show n-i-155610*k+i+155610*k=n by omega] at hh
  rw [forms_mul,forms_mul,forms_pow,forms_pow,forms_pow]
  exact hh
theorem Layered.sub (hn : l + i + 155610*k ≤ n) :
    U^i * V^(n-i-155610*k) * B^k ≤ V^n := by
  have hh := mul_le_mul' (mul_le_mul' (pow_le_pow_left' h.small i)
    (le_refl (V^(n-i-155610*k)))) (pow_le_pow_left' h.large k)
  rwa [←pow_mul,←pow_add,←pow_add,show i+(n-i-155610*k)+155610*k=n by omega] at hh
theorem Layered.other (hn : l + i + 155610*k ≤ n) (ht : t ≤ 17290*k)
    (y : ι) (hy : y ∈ T) (h' : y ≠ z) :
    forms (U^i * V^(n-i-155610*k) * B^k) ≤ lands P (forms V^n) (u y) t := by
  have hb := below_power (h.rest y hy h') k
  rw [mul_pow,←pow_mul,thick_eq_pow (u y),←pow_mul,←thick_eq_pow] at hb
  have hs := forms_mono (mul_le_mul' (pow_le_pow_left' h.small i)
    (le_refl (V^(n-i-155610*k))))
  rw [←pow_add,forms_pow] at hs
  rw [forms_mul,forms_pow B]
  have hh := below_product (hs.trans (le_sup_right (a:=P))) hb
  rw [mul_left_comm,←pow_add,show i+(n-i-155610*k)+155610*k=n by omega] at hh
  exact hh.trans (sup_le_sup le_rfl (Ideal.mul_mono (thick_anti _ ht) le_rfl))
end Dew71
end
end

/- AtlasDewSeparation71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
theorem Layered.lift (h : Layered P V T u z l U B)
    (hn : l + t + 155610*k ≤ n) (ht : t ≤ 17290*k)
    (j : ℕ) (hi : i+j=t)
    (hg : g ∈ thick (u z) 1 ^ i * forms V^n) :
    ∃ p ∈ V^n,g-p ∈ lands P (forms V^n) (u z) t ∧
      ∀ y ∈ T,y ≠ z → p ∈ lands P (forms V^n) (u y) t := by
  induction j generalizing i g with
  | zero =>
    have he : i = t := by omega
    rw [he,←thick_eq_pow] at hg
    exact ⟨0,zero_mem _,by rw [sub_zero];exact Ideal.mem_sup_right hg,
      fun _ _ _ => zero_mem _⟩
  | succ j ih =>
    have hl : l+i+155610*k ≤ n := by omega
    obtain ⟨p,hp,he⟩ := (h.approx hl).lift hg
    rw [←mul_assoc,←pow_succ'] at he
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp he
    obtain ⟨w,hw,he',hy⟩ := ih (i:=i+1) (by omega) hb
    refine ⟨p+w,add_mem (h.sub hl hp) hw,?_,?_⟩
    · rw [←sub_sub,←hab,add_sub_assoc]
      exact add_mem (Ideal.mem_sup_left ha) he'
    · intro y hyt hyz
      exact add_mem (h.other hl ht y hyt hyz (forms_mem hp)) (hy y hyt hyz)
theorem Layered.separate (h : ∀ z ∈ T,∃ l U B,Layered P V T u z l U B) :
    ∃ L : ℕ,∀ t n : ℕ,10*t+L ≤ n → Separates P (forms V ^ n) (V^n) T u t := by
  choose! l U B h' using h
  let a := T.sup l
  refine ⟨a+155610,fun t n hn => ⟨forms_le.mp (forms_pow V n).le,?_⟩⟩
  intro z hz p hp
  let k := t/17290+1
  have ht : t ≤ 17290*k := by unfold k;omega
  have hl : l z ≤ a := le_sup hz
  have hk : l z+t+155610*k ≤ n := by
    have hv : 155610*k ≤ 9*t+155610 := by
      unfold k
      rw [mul_add,mul_one]
      exact Nat.add_le_add_right ((show 155610*(t/17290) = 9*(17290*(t/17290))
        by rw [←mul_assoc,show 9*17290=155610 by decide]).trans_le (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))) _
    generalize (155610*k) = b at hv ⊢
    generalize (155610:ℕ) = c at hv hn
    omega
  have hh : p ∈ thick (u z) 1 ^ 0 * forms V ^ n := by simpa using hp
  exact (h' z hz).lift hk ht t (zero_add _) hh
end Dew71
end
end

/- AtlasDewPicks71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
variable {κ : Type} [DecidableEq κ] {F : κ → MvPolynomial σ E}
  {s b c : Finset κ} {e : κ} {f : Set (MvPolynomial σ E)}
theorem forms_span (f : Set (MvPolynomial σ E)) :
    forms (Submodule.span E f) = Ideal.span f := by
  exact le_antisymm (forms_le.mpr (Submodule.span_le.mpr Ideal.subset_span))
    (Ideal.span_le.mpr fun _ hp => forms_mem (Submodule.subset_span hp))
def picked (F : κ → MvPolynomial σ E) (s : Finset κ) (n : ℕ) :=
  {p | ∃ b ⊆ s,b.card=n ∧ (∏ i ∈ b,F i)=p}
def picks (F : κ → MvPolynomial σ E) (s : Finset κ) (n : ℕ) :=
  Submodule.span E (picked F s n)
theorem picks_sub (hF : ∀ i,F i ∈ V) (s : Finset κ) (n : ℕ) :
    picks F s n ≤ V^n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl,rfl⟩
  clear hb
  induction b using Finset.induction_on with
  | empty => simp [Submodule.one_le.mp (le_refl (1 : Submodule E (MvPolynomial σ E)))]
  | @insert i b hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact Submodule.mul_mem_mul (hF _) ih
theorem picks_insert (he : e ∈ s) (n : ℕ) :
    Ideal.span {F e} * forms (picks F (s.erase e) n) ≤ forms (picks F s (n+1)) := by
  rw [picks,forms_span,picks,forms_span]
  change Submodule.span (MvPolynomial σ E) {F e} *
    Submodule.span (MvPolynomial σ E) _ ≤ _
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,p,⟨b,hb,rfl,rfl⟩,rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp ha
  have hn : e ∉ b := fun h => notMem_erase _ _ (hb h)
  exact Ideal.subset_span ⟨insert e b,insert_subset he (hb.trans (erase_subset ..)),
    card_insert_of_notMem hn,prod_insert hn⟩
theorem pick_unit (F : κ → MvPolynomial σ E) (s : Finset κ) :
    forms (picks F s 0) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  exact forms_mem (Submodule.subset_span ⟨∅,empty_subset _,card_empty,prod_empty⟩)
end Dew71
end
end

/- AtlasDewPickGen71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
variable {κ : Type} [DecidableEq κ] {F : κ → MvPolynomial σ E}
  {s b c : Finset κ} {e : κ} {f : Set (MvPolynomial σ E)}
def siteIdeal (F : κ → MvPolynomial σ E) (s : Finset κ) := Ideal.span (F '' (s : Set κ))
theorem siteIdeal_mul (h : ∀ e ∈ s,Ideal.span {F e} * J ≤ A) :
    siteIdeal F s * J ≤ A := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  induction ha using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,hi,rfl⟩ := hp
    exact h i hi (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb)
  | zero => simp
  | add p q _ _ hp hq => rw [add_mul];exact add_mem hp hq
  | smul r p _ hp => rw [smul_eq_mul,mul_assoc];exact Ideal.mul_mem_left _ _ hp
theorem picks_generate (hF : ∀ i,F i ∈ V)
    (h : ∀ c ⊆ s,s.card < c.card+n → forms V ≤ P ⊔ siteIdeal F c ⊔ D*forms V) :
    LocalGen P D (forms V ^ n) (forms (picks F s n)) := by
  refine ⟨?_,((forms_mono (picks_sub hF _ _)).trans (forms_pow V n).le).trans le_sup_right⟩
  induction n generalizing s with
  | zero => rw [pick_unit];simp
  | succ n ih =>
    have hh := Ideal.mul_mono (h s (Subset.refl _) (by omega)) (le_refl (forms V^n))
    rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_succ'] at hh
    refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
      (le_sup_left.trans le_sup_left)) ?_) le_sup_right)
    apply siteIdeal_mul
    intro i hi
    have hs : ∀ c ⊆ s.erase i,(s.erase i).card < c.card+n →
        forms V ≤ P ⊔ siteIdeal F c ⊔ D*forms V := by
      intro c hc hn
      rw [card_erase_of_mem hi] at hn
      exact h c (hc.trans (erase_subset ..)) (by omega)
    have hm := Ideal.mul_mono (le_refl (Ideal.span {F i})) (ih hs)
    rw [Ideal.mul_sup,Ideal.mul_sup,mul_left_comm _ D] at hm
    refine hm.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right (picks_insert hi n)) ?_)
    rw [pow_succ']
    exact Ideal.mul_mono le_rfl (Ideal.mul_mono
      ((Ideal.span_singleton_le_iff_mem _).mpr (forms_mem (hF i))) le_rfl)
end Dew71
end
end

/- AtlasDewPickVanish71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
variable {κ : Type} [DecidableEq κ] {F : κ → MvPolynomial σ E}
  {s b c : Finset κ} {e : κ} {f : Set (MvPolynomial σ E)}
theorem product_vanish (hF : ∀ i,F i ∈ V) (h : ∀ i ∈ c,F i ∈ P ⊔ D * forms V)
    (b : Finset κ) :
    Ideal.span {∏ i ∈ b,F i} ≤ P ⊔ D^(b ∩ c).card * forms V^b.card := by
  induction b using Finset.induction_on with
  | empty => simp
  | @insert i b hi ih =>
    rw [prod_insert hi,←Ideal.span_singleton_mul_span_singleton,card_insert_of_notMem hi]
    by_cases hic : i ∈ c
    · have hn : i ∉ b ∩ c := fun h => hi (mem_inter.mp h).1
      rw [insert_inter_of_mem hic,card_insert_of_notMem hn,pow_succ',pow_succ' (forms V),
        mul_mul_mul_comm]
      exact below_product ((Ideal.span_singleton_le_iff_mem _).mpr (h i hic)) ih
    · rw [insert_inter_of_notMem hic,pow_succ',mul_left_comm]
      exact below_product ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_sup_right (forms_mem (hF _)))) ih
theorem picks_vanish (hF : ∀ i,F i ∈ V) (h : ∀ i ∈ c,F i ∈ P ⊔ D * forms V)
    (hb : ∀ b ⊆ s,b.card=n → t ≤ (b ∩ c).card) :
    forms (picks F s n) ≤ P ⊔ D^t * forms V^n := by
  rw [picks,forms_span,Ideal.span_le]
  rintro _ ⟨b,hs,rfl,rfl⟩
  apply (Ideal.span_singleton_le_iff_mem _).mp
  exact (product_vanish hF h b).trans (sup_le_sup le_rfl
    (Ideal.mul_mono (Ideal.pow_le_pow_right (hb b hs rfl)) le_rfl))
theorem siteIdeal_union (F : κ → MvPolynomial σ E) (s c : Finset κ) :
    siteIdeal F (s ∪ c) = siteIdeal F s ⊔ siteIdeal F c := by
  rw [siteIdeal,siteIdeal,siteIdeal,coe_union,Set.image_union,Ideal.span_union]
theorem omit_sites (h : forms V ≤ P ⊔ siteIdeal F (s ∪ c) ⊔ D*forms V)
    (hc : ∀ i ∈ c,F i ∈ P ⊔ D*forms V) :
    forms V ≤ P ⊔ siteIdeal F s ⊔ D*forms V := by
  have hh : siteIdeal F c ≤ P ⊔ D*forms V := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hc _ hi
  rw [siteIdeal_union,←sup_assoc] at h
  exact h.trans (sup_le (sup_le le_sup_left (hh.trans (sup_le_sup le_sup_left le_rfl)))
    le_sup_right)
end Dew71
end
end

/- AtlasDewSites71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}
structure Sites (f : Family) (P : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (T : Finset K) (u : K → σ → E) (F : I → MvPolynomial σ E) : Prop where
  labels : T ⊆ f.labels
  entry : ∀ i,F i ∈ V
  generate : ∀ z ∈ T,∀ c : Finset I,106532 ≤ c.card →
    forms V ≤ P ⊔ siteIdeal F c ⊔ thick (u z) 1*forms V
  dead : ∀ z ∈ T,∀ i ∈ f.misses z,F i ∈ P ⊔ thick (u z) 1*forms V
  point : ∀ z ∈ T,∃ l U,U ≤ V ∧
    LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)
theorem Family.many_misses (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hn : y ≠ z)
    (b : Finset I) (hb : b ⊆ f.hits z) (he : b.card=155610) :
    17290 ≤ (b ∩ f.misses y).card := by
  have hu : b ∩ f.hits y ⊆ f.hits z ∩ f.hits y := inter_subset_inter hb (Subset.refl _)
  have hh := (card_le_card hu).trans (f.pair_hits hz hy hn.symm)
  have ha := card_inter_add_card_sdiff b (f.hits y)
  rw [Family.misses,←sdiff_eq_inter_compl]
  omega
theorem Family.large_set (f : Family) (z : K) (c : Finset I) (hc : c ⊆ f.hits z)
    (hs : (f.hits z).card < c.card+155610) : 106532 ≤ (c ∪ f.misses z).card := by
  have hd : Disjoint c (f.hits z)ᶜ := Finset.disjoint_left.mpr fun _ hi hi' =>
    mem_compl.mp hi' (hc hi)
  rw [Family.misses,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
  omega
theorem Sites.separate (h : Sites f P V T u F) :
    ∃ L : ℕ,∀ t n : ℕ,10*t+L ≤ n → Separates P (forms V ^ n) (V^n) T u t := by
  apply Layered.separate
  intro z hz
  obtain ⟨l,U,hu,hg⟩ := h.point z hz
  obtain ⟨n,hn⟩ : ∃ n : ℕ,n=155610 := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t : ℕ,t=17290 := ⟨_,rfl⟩
  refine ⟨l,U,picks F (f.hits z) n,hu,?_,hg,?_,?_⟩
  · rw [←hn]
    exact picks_sub h.entry (f.hits z) n
  · rw [←hn]
    exact picks_generate (n:=n) (s:=f.hits z) h.entry fun c hc hs =>
      omit_sites (h.generate z hz _ (f.large_set _ _ hc (by rwa [←hn]))) (h.dead z hz)
  · intro y hy h'
    rw [←hn,←ht,lands,thick_eq_pow]
    exact picks_vanish (n:=n) (s:=f.hits z) (t:=t) h.entry (h.dead y hy)
      (fun b hb he => by
        rw [ht]
        exact Family.many_misses (h.labels hz) (h.labels hy) h' b hb (he.trans hn))
end Dew71
end
end

/- AtlasDewKnock71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset
open scoped Classical Pointwise
variable {R : Type} [CommRing R]
  {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
def Kills (J C A «Z» : Ideal R) : Prop := ∃ r : ℕ,A^(r+1)*«Z» ≤ C*J^r
theorem Kills.mono (h : Kills J C A «Z») (hF : F ≤ «Z») : Kills J C A F := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,(Ideal.mul_mono le_rfl hF).trans hr⟩
theorem knock (hA : A ≤ J) (hB : B ≤ J) (hZ : A*«Z» ≤ C ⊔ B*«Z» ⊔ J*F)
    (hF : A^(n+1)*F ≤ C*J^n) (m : ℕ) :
    A^(n+1+m)*«Z» ≤ C*J^(n+m) ⊔ B^m*(A^(n+1)*«Z») := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hv : A^(n+1+m.succ)*«Z» = (A^(n+1+m))*(A*«Z») := by
      rw [show n+1+m.succ=n+1+m+1 by omega,←mul_assoc,←pow_succ]
    rw [hv]
    have hh := Ideal.mul_mono (le_refl (A^(n+1+m))) hZ
    rw [Ideal.mul_sup,Ideal.mul_sup,mul_comm _ C,mul_left_comm _ B,mul_left_comm _ J] at hh
    have h1 : A^(n+1+m) ≤ J^(n+m.succ) := by
      rw [show n+1+m=n+m.succ by omega]
      exact Ideal.pow_right_mono hA _
    refine hh.trans (sup_le (sup_le ((Ideal.mul_mono le_rfl h1).trans le_sup_left)
      ?_) ?_)
    · have h' := Ideal.mul_mono (le_refl B) ih
      rw [Ideal.mul_sup,mul_left_comm B C,←mul_assoc B (B^m),←pow_succ'] at h'
      rw [show n+m.succ=n+m+1 by omega,pow_succ' J]
      exact h'.trans (sup_le_sup (Ideal.mul_mono le_rfl (Ideal.mul_mono hB le_rfl)) le_rfl)
    · rw [pow_add A (n+1) m,mul_comm (A^(n+1)),mul_assoc (A^m)]
      have ht := Ideal.mul_mono (Ideal.pow_right_mono hA m) hF
      rw [mul_left_comm (J^m) C,mul_comm (J^m) (J^n),←pow_add] at ht
      have hu := Ideal.mul_mono (le_refl J) ht
      rw [mul_left_comm J C,←pow_succ'] at hu
      exact hu.trans le_sup_left
theorem Kills.add (hA : A ≤ J) (hB : B ≤ J) (hZ : A*«Z» ≤ C ⊔ B*«Z» ⊔ J*F)
    (hF : Kills J C A F) (hb : Kills J C B «Z») : Kills J C A «Z» := by
  obtain ⟨n,hn⟩ := hF
  obtain ⟨m,hm⟩ := hb
  refine ⟨n+(m+1),?_⟩
  rw [show n+(m+1)+1=n+1+(m+1) by omega]
  refine (knock hA hB hZ hn (m+1)).trans (sup_le le_rfl ?_)
  have hh := Ideal.mul_mono hm (Ideal.pow_right_mono hA (n+1))
  rw [mul_assoc,mul_comm «Z»,mul_assoc C,←pow_add,show m+(n+1)=n+(m+1) by omega] at hh
  exact hh
end Dew71
end
end

/- AtlasDewFoldKills71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset
open scoped Classical Pointwise
variable {R : Type} [CommRing R]
  {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
theorem Kills.zero (J C A : Ideal R) : Kills J C A ⊥ :=
  ⟨0,by simp⟩
theorem Kills.bot (J C «Z» : Ideal R) : Kills J C ⊥ «Z» :=
  ⟨0,by simp⟩
theorem Kills.row (hA : A ≤ J) (h : A*«Z» ≤ C ⊔ J*F) (hF : Kills J C A F) :
    Kills J C A «Z» :=
  Kills.add hA (bot_le : (⊥ : Ideal R) ≤ J) (by simpa using h) hF (Kills.bot ..)
theorem Kills.of_linear (hA : A ≤ J) (hB : B ≤ J)
    (h : A*«Z» ≤ C ⊔ B*«Z») (hb : Kills J C B «Z») : Kills J C A «Z» :=
  Kills.add hA hB (by simpa using h) (Kills.zero ..) hb
theorem Kills.fold (hA : A ≤ J) (hB : B ≤ J)
    (h : Kills J (C ⊔ B*«Z») A «Z») (hb : Kills J C B «Z») : Kills J C A «Z» := by
  obtain ⟨r,hr⟩ := h
  have hA' : A^(r+1) ≤ J^(r+1) := Ideal.pow_right_mono hA _
  have hB' : B*J^r ≤ J^(r+1) := by rw [pow_succ'];exact Ideal.mul_mono hB le_rfl
  have hb' : Kills (J^(r+1)) (C*J^r) (B*J^r) «Z» := by
    obtain ⟨n,hn⟩ := hb
    refine ⟨n,?_⟩
    rw [mul_pow,←pow_mul,←pow_mul,mul_right_comm,mul_assoc C,←pow_add]
    have hh := Ideal.mul_mono hn (le_refl (J^(r*(n+1))))
    rw [mul_assoc C,←pow_add,show n+r*(n+1)=r+(r+1)*n by
      simp [mul_add,add_mul,add_comm,add_left_comm]] at hh
    exact hh
  rw [Ideal.sup_mul,mul_right_comm B] at hr
  obtain ⟨n,hn⟩ := Kills.of_linear hA' hB' hr hb'
  rw [←pow_mul,←pow_mul,mul_assoc C,←pow_add] at hn
  refine ⟨r+(r+1)*n,?_⟩
  rw [show r+(r+1)*n+1=(r+1)*(n+1) by rw [mul_add,mul_one];omega]
  exact hn
end Dew71
end
end
