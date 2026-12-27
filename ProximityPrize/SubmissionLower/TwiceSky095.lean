-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky094
import ProximityPrize.SubmissionLower.TwiceSky050
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialRoot -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss
open MvPolynomial (degreeOf)
open scoped Polynomial Classical
section
variable {k : Type} [Field k]
abbrev Pair (k : Type) [Field k] := MvPolynomial (Fin 2) k
def insertV (k : Type) [Field k] : Polynomial k →ₐ[k] Pair k :=
  Polynomial.aeval (MvPolynomial.X 0)
def takeV (k : Type) [Field k] : Pair k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![Polynomial.X,0]
theorem take_insert (f : Polynomial k) : takeV k (insertV k f) = f := by
  have e : (takeV k).comp (insertV k) = AlgHom.id k _ := by
    ext
    simp only [AlgHom.comp_apply,AlgHom.id_apply,insertV,Polynomial.aeval_X,
      takeV,MvPolynomial.aeval_X];rfl
  exact DFunLike.congr_fun e f
theorem insert_take {F : Pair k} (hw : degreeOf 1 F = 0) : insertV k (takeV k F) = F := by
  let g := (insertV k).comp (takeV k)
  let i := AlgHom.id k (Pair k)
  apply MvPolynomial.hom_congr_vars (f₁:=g.toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (g.commutes c).trans (i.commutes c).symm
  intro j hj _
  change insertV k (takeV k (MvPolynomial.X j)) = MvPolynomial.X j
  rw [takeV,MvPolynomial.aeval_X]
  fin_cases j
  · exact Polynomial.aeval_X (R:=k) _
  exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
theorem insert_degree (f : Polynomial k) : degreeOf 0 (insertV k f) = f.natDegree := by
  have e : MvPolynomial.finSuccEquiv k 1 (insertV k f) =
      f.map (MvPolynomial.C (σ:=Fin 1)) := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.map_add]
    | monomial n a =>
      rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,insertV,
        Polynomial.aeval_X,Polynomial.aeval_C,map_mul,map_pow,
        AlgEquiv.commutes,MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_mul,
        Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
      rfl
  rw [←MvPolynomial.natDegree_finSuccEquiv,e,
    Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)]
theorem take_prime {F : Pair k} (hw : degreeOf 1 F = 0)
    (hp : Prime F) : Prime (takeV k F) := by
  constructor
  · intro hh
    exact hp.ne_zero ((insert_take hw).symm.trans (by rw [hh,map_zero]))
  constructor
  · intro hh
    exact hp.not_isUnit ((insert_take hw) ▸ hh.map (insertV k))
  intro a b hab
  have ht := map_dvd (insertV k) hab
  rw [map_mul,insert_take hw] at ht
  rcases hp.dvd_or_dvd ht with h|h
  · left
    have he := map_dvd (takeV k) h
    rwa [take_insert] at he
  right
  have he := map_dvd (takeV k) h
  rwa [take_insert] at he
end
def fieldSlots : (Fin 2 ⊕ Fin 3) ≃ Fin 5 :=
  (finSumFinEquiv.trans (Equiv.swap 0 2)).trans (Equiv.swap 1 2)
abbrev Scalar := Ground (Fin 3) Ω
def plane : R →ₐ[Ω] Polynomial Scalar :=
  ((takeV Scalar).restrictScalars Ω).comp (generic fieldSlots Ω)
variable {F G : R}
theorem field_degree (i : Fin 2) (F : R) :
    degreeOf i (generic fieldSlots Ω F) = degreeOf (fieldSlots (.inl i)) F := by
  rw [MvPolynomial.degreeOf_eq_sup,MvPolynomial.degreeOf_eq_sup]
  exact wt_generic fieldSlots (fun m => m i) F
theorem field_free (h : degreeOf 2 F = 0) :
    degreeOf 1 (generic fieldSlots Ω F) = 0 := by rw [field_degree];exact h
theorem plane_degree (h : degreeOf 2 F = 0) : (plane F).natDegree = planeY F := by
  change (takeV Scalar (generic fieldSlots Ω F)).natDegree = _
  rw [←insert_degree,insert_take (field_free h),field_degree]
  rfl
theorem plane_proper (hw : degreeOf 2 F = 0) (hy : 0 < planeY F) :
    Ideal.span {generic fieldSlots Ω F} ≠ ⊤ := by
  intro hh
  have hu := (Ideal.span_singleton_eq_top.mp hh).map (takeV Scalar)
  exact (Nat.ne_of_gt hy) ((plane_degree hw).symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))
theorem plane_prime (hp : Prime F) (hw : degreeOf 2 F = 0) (hy : 0 < planeY F) :
    Prime (plane F) := by
  have ht := (incident_prime fieldSlots hp (plane_proper hw hy)
    (Ideal.mem_span_singleton_self _)).1
  have hn := (map_ne_zero_iff _ (generic_injective fieldSlots Ω)).mpr hp.ne_zero
  exact take_prime (field_free hw) ((Ideal.span_singleton_prime hn).mp ht)
theorem plane_dvd (hp : Prime F) (hw : degreeOf 2 F = 0) (hy : 0 < planeY F)
    (hg : degreeOf 2 G = 0) (he : plane F ∣ plane G) : F ∣ G := by
  apply incident_dvd fieldSlots hp (plane_proper hw hy) (Ideal.mem_span_singleton_self _)
  have hh := map_dvd (insertV Scalar) he
  change insertV Scalar (takeV Scalar (generic fieldSlots Ω F)) ∣ insertV Scalar (takeV Scalar (generic fieldSlots Ω G)) at hh
  rwa [insert_take (field_free hw),insert_take (field_free hg)] at hh
end Iris71.Geo.Radial
end
end

/- IrisRadialUnpack -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Finset Gauss
open scoped Classical
variable {i : Fin 5} {F : R} {n : ℕ} {d : Fin 5 →₀ ℕ}
def unpack (i : Fin 5) : R →ₐ[Ω] Polynomial R :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem unpack_free (hw : degreeOf i F = 0) : unpack i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(unpack i).toRingHom)
    (f₂:=(Polynomial.C : R →+* Polynomial R)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (unpack i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change unpack i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [unpack,aeval_X,ite_eq_right h]
theorem unpack_at (i : Fin 5) (F : R) :
    (unpack i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [unpack_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,unpack,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem unpack_mono (i : Fin 5) (d : Fin 5 →₀ ℕ) (c : Ω) :
    unpack i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,unpack_free hw,map_pow,unpack,aeval_X,ite_eq_left rfl]
theorem unpack_support (h : d ∈ ((unpack i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [unpack_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem unpack_clean (i : Fin 5) (F : R) (n : ℕ) :
    degreeOf i ((unpack i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := unpack_support hd
  exact Finsupp.erase_same.le
theorem unpack_degree (i : Fin 5) (F : R) : (unpack i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := unpack_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
end Iris71.Geo.Radial
end
end

/- IrisRadialQuotient -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss
open MvPolynomial (aeval degreeOf)
open scoped Classical Polynomial
variable {F G : R}
abbrev Root (F : R) := AdjoinRoot (plane F)
def residue (F : R) : R →+* Root F :=
  (AdjoinRoot.mk (plane F)).comp plane.toRingHom
def vertical (F : R) : R →+* Polynomial (Root F) :=
  (Polynomial.mapRingHom (residue F)).comp (unpack 2).toRingHom
theorem residue_dvd (hp : Prime F) (hw : degreeOf 2 F = 0) (hy : 0 < planeY F)
    (hg : degreeOf 2 G = 0) (he : residue F G = 0) : F ∣ G :=
  plane_dvd hp hw hy hg (AdjoinRoot.mk_eq_zero.mp he)
theorem vertical_free (F : R) (hw : degreeOf 2 G = 0) :
    vertical F G = Polynomial.C (residue F G) := by
  change (unpack 2 G).map _ = _
  rw [unpack_free hw,Polynomial.map_C]
theorem vertical_coeff (F G : R) (i : ℕ) :
    (vertical F G).coeff i = residue F ((unpack 2 G).coeff i) := by
  change ((unpack 2 G).map _).coeff i = _
  rw [Polynomial.coeff_map]
theorem vertical_dvd (hp : Prime F) (hw : degreeOf 2 F = 0) (hy : 0 < planeY F)
    (he : vertical F G = 0) : F ∣ G := by
  have hd : Polynomial.C F ∣ unpack 2 G := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply residue_dvd hp hw hy (unpack_clean ..)
    rw [←vertical_coeff,he,Polynomial.coeff_zero]
  have hv := Polynomial.eval_dvd (x:=MvPolynomial.X 2) hd
  rwa [Polynomial.eval_C,unpack_at] at hv
def initial (i : Fin 3) : Scalar := unitMap (Fin 3) Ω (MvPolynomial.X i)
theorem plane_main (i : Fin 2) : plane (MvPolynomial.X (fieldSlots (.inl i))) =
    (![Polynomial.X,0] : Fin 2 → Polynomial Scalar) i := by
  change takeV Scalar (generic fieldSlots Ω (MvPolynomial.X (fieldSlots (.inl i)))) = _
  rw [generic_left,takeV,MvPolynomial.aeval_X]
theorem plane_aux (i : Fin 3) : plane (MvPolynomial.X (fieldSlots (.inr i))) =
    Polynomial.C (initial i) := by
  change takeV Scalar (generic fieldSlots Ω (seedPoly fieldSlots Ω i)) = _
  rw [generic_right,AlgHom.commutes];rfl
theorem plane_X (i : Fin 5) : plane (MvPolynomial.X i) =
    ![Polynomial.C (initial 0),Polynomial.X,0,Polynomial.C (initial 1),Polynomial.C (initial 2)] i := by
  fin_cases i
  · exact plane_aux 0
  · exact plane_main 0
  · exact plane_main 1
  · exact plane_aux 1
  exact plane_aux 2
variable {L : Type} [Field L] [Algebra Ω L]
def row (χ : Scalar →ₐ[Ω] L) (u w : L) : Fin 5 → L :=
  ![Gauss.coord χ 0,u,w,Gauss.coord χ 1,Gauss.coord χ 2]
theorem plane_eval (χ : Scalar →ₐ[Ω] L) (u : L) (G : R) :
    ((plane G).map χ.toRingHom).eval u = aeval (row χ u 0) G := by
  induction G using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    change ((plane (algebraMap Ω R c)).map _).eval _ = _
    rw [plane.commutes]
    change ((Polynomial.C (algebraMap Ω Scalar c)).map _).eval _ = _
    rw [Polynomial.map_C,Polynomial.eval_C];exact χ.commutes c
  | add f g hf hg => rw [map_add,Polynomial.map_add,Polynomial.eval_add,hf,hg,map_add]
  | mul_X f i hf =>
    rw [map_mul,Polynomial.map_mul,Polynomial.eval_mul,hf,map_mul,MvPolynomial.aeval_X,plane_X]
    fin_cases i <;> simp [row,initial,Gauss.coord]
theorem residue_eval (χ : Scalar →ₐ[Ω] L) (τ : Root F →ₐ[Ω] L)
    (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c) (G : R) :
    τ (residue F G) = aeval (row χ (τ (AdjoinRoot.root (plane F))) 0) G := by
  rw [←plane_eval]
  change τ (AdjoinRoot.mk (plane F) (plane G)) = _
  generalize plane G = f
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,Polynomial.map_add,Polynomial.eval_add,hf,hg]
  | monomial n c =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
      Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    congr 1;exact ht c
end Iris71.Geo.Radial
end
end

/- IrisRadialScale -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss MvPolynomial
open scoped Classical
variable {F : R} {d w a b i : ℕ}
def Dims (F : R) (d w a b : ℕ) : Prop :=
  ∀ e ∈ F.support, e 0 + e 1 + e 2 ≤ d ∧ e 1 + 2*e 2 ≤ w ∧ e 3 ≤ a ∧ e 4 ≤ b
theorem dims_plane (hw : degreeOf 2 F = 0) :
    Dims F (planeX F) (planeY F) (planeA F) (planeB F) := by
  intro e he
  have h : e 2 = 0 := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hw.le e he)
  refine ⟨Finset.le_sup (f:=jetF slots) he,?_,monomial_le_degreeOf 3 he,monomial_le_degreeOf 4 he⟩
  rw [h,mul_zero,add_zero]
  exact monomial_le_degreeOf 1 he
theorem dims_raw {H : Flow.Raw} (hf : Flow.Fits H d w a b) :
    Dims (Flow.includeRaw H) d w a b := by
  intro e he
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf e (by rwa [Flow.raw_support] at he)
  exact ⟨by omega,by omega,h₄,h₅⟩
theorem Dims.bound (h : Dims F d w a b) : degreeOf 2 F ≤ w / 2 := by
  rw [degreeOf_le_iff]
  intro e he
  have := (h e he).2.1
  omega
theorem Dims.unpackV (h : Dims F d w a b) :
    Dims ((unpack 1 F).coeff i) (d-i) (w-i) a b := by
  intro e he
  obtain ⟨g,hg,rfl,rfl⟩ := unpack_support he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h g hg
  simp only [Finsupp.erase_same,Finsupp.erase_ne (by decide : (0 : Fin 5) ≠ 1),
    Finsupp.erase_ne (by decide : (2 : Fin 5) ≠ 1),Finsupp.erase_ne (by decide : (3 : Fin 5) ≠ 1),
    Finsupp.erase_ne (by decide : (4 : Fin 5) ≠ 1)]
  exact ⟨by omega,by omega,h₃,h₄⟩
theorem Dims.unpackW (h : Dims F d w a b) :
    Dims ((unpack 2 F).coeff i) (d-i) (w-2*i) a b := by
  intro e he
  obtain ⟨g,hg,rfl,rfl⟩ := unpack_support he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h g hg
  simp only [Finsupp.erase_same,Finsupp.erase_ne (by decide : (0 : Fin 5) ≠ 2),
    Finsupp.erase_ne (by decide : (1 : Fin 5) ≠ 2),Finsupp.erase_ne (by decide : (3 : Fin 5) ≠ 2),
    Finsupp.erase_ne (by decide : (4 : Fin 5) ≠ 2)]
  exact ⟨by omega,by omega,h₃,h₄⟩
variable {L : Type} [Field L] [Algebra Ω L] {χ : Scalar →ₐ[Ω] L}
variable {V : ValuationSubring L} {α : Fin 3 → L} {q v : L}
theorem Dims.scale (h : Dims F d w a b) (hc : Scale χ V α)
    (hq : q ∈ V) (hv : q*(α 0*v) ∈ V) :
    Gauss.cost α a b d * q^w * aeval (row χ v 0) F ∈ V := by
  rw [as_sum F,map_sum,Finset.mul_sum]
  apply V.sum_mem
  intro e he
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h e he
  obtain ⟨d',hd⟩ := Nat.exists_eq_add_of_le (by omega : e 0 + e 1 ≤ d)
  obtain ⟨w',hw⟩ := Nat.exists_eq_add_of_le (by omega : e 1 ≤ w)
  obtain ⟨a',ha⟩ := Nat.exists_eq_add_of_le h₂
  obtain ⟨b',hb⟩ := Nat.exists_eq_add_of_le h₃
  have hh : algebraMap Ω L (F.coeff e) *
      ((α 0*Gauss.coord χ 0)^e 0 * (q*(α 0*v))^e 1 * (0:L)^e 2 *
       (α 1*Gauss.coord χ 1)^e 3 * (α 2*Gauss.coord χ 2)^e 4) *
      (α 0^d' * q^w' * α 1^a' * α 2^b') ∈ V := by
    exact mul_mem (mul_mem (hc.base _) (mul_mem (mul_mem (mul_mem
      (mul_mem (pow_mem (hc.position 0) _) (pow_mem hv _)) (pow_mem V.zero_mem _))
      (pow_mem (hc.position 1) _)) (pow_mem (hc.position 2) _)))
      (mul_mem (mul_mem (mul_mem (pow_mem (hc.member _) _) (pow_mem hq _))
        (pow_mem (hc.member _) _)) (pow_mem (hc.member _) _))
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_five]
  change Gauss.cost α a b d * q^w * (algebraMap Ω L (F.coeff e) *
    (Gauss.coord χ 0^e 0 * v^e 1 * (0:L)^e 2 * Gauss.coord χ 1^e 3 * Gauss.coord χ 2^e 4)) ∈ V
  convert hh using 1
  simp only [Gauss.cost,hd,hw,ha,hb,pow_add,mul_pow]
  ring
end Iris71.Geo.Radial
end
end

/- IrisRadialCaps -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss
open MvPolynomial (aeval degreeOf)
open Polynomial (C)
open scoped Classical
variable {F Q : R} {d w a b i : ℕ}
variable {L : Type} [Field L]
theorem rescale_cost {α : Fin 3 → L} {q : L} (hα : α 0 ≠ 0) (hq : q ≠ 0)
    (hi : i ≤ d) (hj : 2*i ≤ w) :
    Gauss.cost α a b d * q^w * (α 0 * q^2)⁻¹^i =
      Gauss.cost α a b (d-i) * q^(w-2*i) := by
  simp only [Gauss.cost,pow_sub₀ _ hα hi,pow_sub₀ _ hq hj,
    pow_mul,mul_inv,mul_pow,inv_pow]
  ring
variable [Algebra Ω L] {χ : Scalar →ₐ[Ω] L} {V : ValuationSubring L}
variable {α : Fin 3 → L} {q : L} {τ : Root F →ₐ[Ω] L}
theorem plane_unpack (χ : Scalar →ₐ[Ω] L) (F : R) : (plane F).map χ.toRingHom =
    (unpack 1 F).map (aeval (row χ 0 0)).toRingHom := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [unpack_free (MvPolynomial.degreeOf_C _ _),Polynomial.map_C]
    change (plane (algebraMap Ω R c)).map _ = C (aeval _ (algebraMap Ω R c))
    rw [plane.commutes,AlgHom.commutes]
    change (C (algebraMap Ω Scalar c)).map _ = _
    rw [Polynomial.map_C];exact congrArg C (χ.commutes c)
  | add f g hf hg => rw [map_add,map_add,Polynomial.map_add,Polynomial.map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,Polynomial.map_mul,Polynomial.map_mul,hf,plane_X,
      unpack,MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [row,initial,Gauss.coord]
theorem plane_cap (hw : degreeOf 2 F = 0) :
    PlaneCap (plane F) (planeA F) (planeB F) (planeX F) := by
  intro L _ _ χ V α hc i
  rw [Polynomial.coeff_C_mul,shrink_coeff,plane_unpack,Polynomial.coeff_map]
  by_cases hi : i ≤ planeX F
  · have h := ((dims_plane hw).unpackV (i:=i)).scale hc V.one_mem
      (v:=0) (by rw [mul_zero,mul_zero];exact V.zero_mem)
    rw [one_pow,mul_one,Gauss.cost,pow_sub₀ _ (hc.nonzero 0) hi] at h
    rw [Gauss.cost,inv_pow]
    change _ * (aeval (row χ 0 0) _ * _) ∈ V
    rw [mul_comm (aeval (row χ 0 0) _),←mul_assoc,mul_assoc (_ * _) (α 0^_)]
    exact h
  have hh : degreeOf 1 F ≤ planeX F := MvPolynomial.degreeOf_le_iff.mpr fun e he => by
    have := (dims_plane hw e he).1
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    (((unpack_degree 1 F).trans hh).trans_lt (lt_of_not_ge hi)),map_zero,zero_mul,mul_zero]
  exact V.zero_mem
theorem Dims.atRoot (h : Dims Q d w a b) (hc : Scale χ V α)
    (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c)
    (hq : Normal V (α 0*τ (AdjoinRoot.root (plane F))) q) :
    Gauss.cost α a b d * q^w * τ (residue F Q) ∈ V := by
  rw [residue_eval χ τ ht]
  exact h.scale hc hq.scale hq.slot
theorem Dims.scale_vertical (h : Dims Q d w a b) (hc : Scale χ V α)
    (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c)
    (hq : Normal V (α 0*τ (AdjoinRoot.root (plane F))) q) :
    Within V (C (Gauss.cost α a b d * q^w) *
      shrink (α 0*q^2) ((vertical F Q).map τ.toRingHom)) := by
  intro i
  rw [Polynomial.coeff_C_mul,shrink_coeff,Polynomial.coeff_map,vertical_coeff]
  by_cases he : (unpack 2 Q).coeff i = 0
  · rw [he,map_zero,map_zero,zero_mul,mul_zero];exact V.zero_mem
  obtain ⟨e,he'⟩ := MvPolynomial.support_nonempty.mpr he
  obtain ⟨g,hg,hgi,_⟩ := unpack_support he'
  obtain ⟨h₀,h₁,_⟩ := h g hg
  rw [mul_comm (τ.toRingHom _),←mul_assoc,
    rescale_cost (hc.nonzero 0) hq.nonzero (by omega) (by omega)]
  exact (h.unpackW (i:=i)).atRoot hc ht hq
end Iris71.Geo.Radial
end
end

/- IrisRadialTrim -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss
open Polynomial (C)
open scoped Classical
variable {F Q D N : R} {d w A B x y a b j r : ℕ}
variable {L : Type} [Field L]
theorem scale_shift {α : Fin 3 → L} {q z u : L}
    (hx : 0 < x) (hy : 0 < y) (a b : ℕ) :
    (Gauss.cost α a b (x-1)*q^(y-1)*z) * ((α 0*q^2)*u) =
    Gauss.cost α a b x*q^(y+1)*(z*u) := by
  have h₀ : α 0^x = α 0^(x-1)*α 0 := by rw [←pow_succ,Nat.sub_add_cancel hx]
  have h₁ : q^(y+1) = q^(y-1)*q^2 := by rw [←pow_add,show y-1+2=y+1 by omega]
  rw [Gauss.cost,Gauss.cost,h₀,h₁]
  ring
theorem scale_balance (α : Fin 3 → L) (q z u : L) (A B d w a b x y r : ℕ) :
    (Gauss.cost α a b x*q^y*z)^r * (Gauss.cost α A B d*q^w*u) =
    Gauss.cost α (A+a*r) (B+b*r) (d+x*r) * q^(w+y*r) * (z^r*u) := by
  simp only [Gauss.cost,pow_add,pow_mul,mul_pow]
  ring
structure Balance (F N D : R) (x y a b : ℕ) (G : Root F) : Prop where
  positive : 0 < y
  ordered : y ≤ x
  top : Dims N x (y+1) a b
  bottom : Dims D (x-1) (y-1) a b
  equation : residue F D * G = -residue F N
variable {G : Root F} {Q' : Polynomial (Root F)}
theorem Balance.cap (p : Balance F N D x y a b G) (h : Dims Q d w A B)
    (hf : vertical F Q = (Polynomial.X-C G)^j*Q') (hi : j ≤ d) (hj : 2*j ≤ w)
    (hn : Q'.natDegree ≤ j+r) :
    RootCap (plane F) (residue F D ^ r * Q'.eval G)
      (A+a*r) (B+b*r) (d-j+(x-1)*r) (w-2*j+(y-1)*r) := by
  intro L _ _ χ V α hc τ ht q hq
  have hb := p.bottom.atRoot hc ht hq
  have hb' : (Gauss.cost α a b (x-1)*q^(y-1)*τ (residue F D)) *
      ((α 0*q^2)*τ G) ∈ V := by
    rw [scale_shift (p.positive.trans_le p.ordered) p.positive,←map_mul,p.equation,
      map_neg,mul_neg]
    exact neg_mem (p.top.atRoot hc ht hq)
  have he := h.scale_vertical hc ht hq
  rw [hf,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C] at he
  have hu := shrink_trim (mul_ne_zero (hc.nonzero 0) (pow_ne_zero _ hq.nonzero))
    he (Polynomial.natDegree_map_le.trans hn) hb hb'
  rw [rescale_cost (hc.nonzero 0) hq.nonzero hi hj,
    Polynomial.eval_map_apply,scale_balance] at hu
  rw [map_mul,map_pow]
  exact hu
end Iris71.Geo.Radial
end
end

/- IrisRadialNear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Koala73.Geometry MvPolynomial
open scoped Classical
variable {σ k L : Type} [Field k] [Field L] [Algebra k L]
variable {V : ValuationSubring L} {a b c d t : L}
theorem Near.add (ha : Near V t a b) (hc : Near V t c d) : Near V t (a+c) (b+d) := by
  unfold Near
  rw [add_sub_add_comm]
  exact Multiple.sum ha hc
theorem Near.mul (ha : Near V t a b) (hc : Near V t c d) (hb : b ∈ V) (h : c ∈ V) :
    Near V t (a*c) (b*d) := by
  unfold Near
  rw [show a*c-b*d=(a-b)*c+b*(c-d) by ring]
  exact (Multiple.right ha h).sum (Multiple.left hc hb)
theorem live_base (h : ∀ c : k, algebraMap k L c ∈ V) {x : k} (hx : x ≠ 0) :
    Live V (algebraMap k L x) := by
  intro he
  rcases V.mem_nonunits_iff_or.mp he with he|he
  · exact hx ((map_eq_zero_iff _ (algebraMap k L).injective).mp he)
  exact he (by rw [←map_inv₀];exact h _)
structure Approx (V : ValuationSubring L) (t : L) (x : σ → L) (z : σ → k) : Prop where
  base : ∀ c : k, algebraMap k L c ∈ V
  positive : t ∈ V.nonunits
  near : ∀ i, Near V t (x i) (algebraMap k L (z i))
variable {x : σ → L} {z : σ → k} {F : MvPolynomial σ k} {n : ℕ}
theorem Approx.eval (h : Approx V t x z) (F : MvPolynomial σ k) :
    Near V t (aeval x F) (algebraMap k L (aeval z F)) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,aeval_C,Algebra.algebraMap_self_apply,Near,sub_self]
    exact Multiple.zero _ _
  | add f g hf hg => rw [map_add,map_add,map_add];exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,aeval_X,aeval_X]
    exact hf.mul (h.near i) (h.base _) ((h.near i).bound h.positive (h.base _))
theorem Approx.live (h : Approx V t x z) (hf : aeval z F ≠ 0) : Live V (aeval x F) :=
  (h.eval F).live h.positive (live_base h.base hf)
theorem Approx.low (h : Approx V t x z) (hf : aeval z F = 0) : Multiple V t (aeval x F) := by
  have h' := h.eval F
  rwa [Near,hf,map_zero,sub_zero] at h'
theorem Approx.order (h : Approx V t x z) (hf : F ∈ thick z n) :
    Multiple V (t^n) (aeval x F) := by
  induction n generalizing F with
  | zero =>
    rw [pow_zero]
    exact ⟨_,(h.eval F).bound h.positive (h.base _),(one_mul _).symm⟩
  | succ n ih =>
    rw [thick_eq_pow,pow_succ,←thick_eq_pow] at hf
    rw [pow_succ]
    refine Submodule.mul_induction_on (C:=fun f => Multiple V (t^n*t) (aeval x f)) hf
      (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [map_mul];exact (ih ha).times (h.low (thick_one.mp hb))
    rw [map_add];exact ha.sum hb
end Iris71.Gauss
end
end

/- IrisRadialBranch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss MvPolynomial
open scoped Classical
variable {F Q : R} {z : Fin 5 → Ω}
theorem plane_deriv (F : R) : plane (pderiv 1 F) = (plane F).derivative := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [pderiv_C,map_zero]
    change 0 = (plane (algebraMap Ω R c)).derivative
    rw [plane.commutes]
    exact Polynomial.derivative_C.symm
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f i hf =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hf,
      map_mul,Polynomial.derivative_mul]
    have hh : plane (pderiv 1 (MvPolynomial.X i)) = (plane (MvPolynomial.X i)).derivative := by
      fin_cases i <;> simp [pderiv_X,plane_X]
    rw [hh];ring
theorem deriv_free (hw : degreeOf 2 F = 0) (i : Fin 5) : degreeOf 2 (pderiv i F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_le_iff]
  intro e he
  have h := degreeOf_le_iff.mp hw.le _ (support_partial he)
  simp only [Finsupp.add_apply] at h
  omega
def basePoint (z : Fin 5 → Ω) : Fin 3 → Ω := ![z 0,z 3,z 4]
variable {L : Type} [Field L] [Algebra Ω L] {χ : Scalar →ₐ[Ω] L}
variable {V : ValuationSubring L} {t u w w' : L}
theorem row_free (χ : Scalar →ₐ[Ω] L) (u w w' : L) (hw : degreeOf 2 F = 0) :
    aeval (row χ u w) F = aeval (row χ u w') F := by
  let f := aeval (R:=Ω) (row χ u w)
  let g := aeval (R:=Ω) (row χ u w')
  apply MvPolynomial.hom_congr_vars (f₁:=f.toRingHom) (f₂:=g.toRingHom) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (f.commutes c).trans (g.commutes c).symm
  intro i hi _
  change aeval (R:=Ω) (row χ u w) (MvPolynomial.X i) =
    aeval (R:=Ω) (row χ u w') (MvPolynomial.X i)
  rw [aeval_X,aeval_X]
  fin_cases i <;> first | rfl | exact (mem_vars_iff_degreeOf_ne_zero.mp hi hw).elim
theorem approx_row (h : Chart χ V t (basePoint z))
    (hu : Near V t u (algebraMap Ω L (z 1))) (hw : Near V t w (algebraMap Ω L (z 2))) :
    Approx V t (row χ u w) z := by
  refine ⟨h.base,h.positive,?_⟩
  intro i
  fin_cases i
  · exact h.near 0
  · exact hu
  · exact hw
  · exact h.near 1
  exact h.near 2
theorem plane_visit (hw : degreeOf 2 F = 0) (hz : aeval z F = 0)
    (hd : aeval z (pderiv 1 F) ≠ 0) (h : Chart χ V t (basePoint z)) :
    Multiple V t ((Polynomial.map χ.toRingHom (plane F)).eval (algebraMap Ω L (z 1))) ∧
    Live V ((Polynomial.map χ.toRingHom (plane F)).derivative.eval (algebraMap Ω L (z 1))) := by
  have hp := approx_row (u:=algebraMap Ω L (z 1)) (w:=algebraMap Ω L (z 2)) h
    (by rw [Near,sub_self];exact .zero _ _) (by rw [Near,sub_self];exact .zero _ _)
  rw [plane_eval,row_free _ _ _ (algebraMap Ω L (z 2)) hw,Polynomial.derivative_map,←plane_deriv,
    plane_eval,row_free _ _ _ (algebraMap Ω L (z 2)) (deriv_free hw 1)]
  exact ⟨hp.low hz,hp.live hd⟩
end Iris71.Geo.Radial
end
end

/- IrisRadialShift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Classical Polynomial
variable {R S : Type} [CommRing R] [CommRing S] {D N : R}
variable {P : Polynomial R} {k : ℕ}
def shift (k : ℕ) (D N : R) (P : Polynomial R) :=
  ∑ i ∈ range (k+1), C (P.coeff i * D^(k-i)) * (Polynomial.X-C N)^i
theorem shift_comp (D N : R) (h : P.natDegree ≤ k) :
    (shift k D N P).comp (C D*Polynomial.X+C N) = C (D^k)*P := by
  rw [shift,Polynomial.sum_comp]
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comp,C_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
    mul_pow,←C_pow,←mul_assoc,←C_mul,mul_assoc,←pow_add,
    Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi)),mul_comm (P.coeff i),
    map_mul,mul_assoc]
theorem shift_eval (D N u : R) (h : P.natDegree ≤ k) :
    (shift k D N P).eval (D*u+N) = D^k * P.eval u := by
  have hh := congrArg (Polynomial.eval u) (shift_comp D N h)
  rwa [eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C,eval_mul,eval_C] at hh
theorem shift_map (f : R →+* S) (D N : R) (k : ℕ) (P : Polynomial R) :
    (shift k D N P).map f = shift k (f D) (f N) (P.map f) := by
  simp only [shift,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,coeff_map,_root_.map_mul,_root_.map_pow]
variable {K : Type} [Field K] {b u d : K} {f g : Polynomial K} {j : ℕ}
theorem shift_factor (hd : d ≠ 0) (hu : d*u = -b) (hf : f = (Polynomial.X-C u)^j*g)
    (hk : f.natDegree ≤ k) :
    shift k d b f =
      Polynomial.X^j * (C (d^k*d⁻¹^j)*g.comp (C d⁻¹*Polynomial.X + C u)) := by
  let t : Polynomial K := C d⁻¹*Polynomial.X + C u
  have ht : (C d*Polynomial.X+C b).comp t = Polynomial.X := by
    rw [add_comp,mul_comp,C_comp,X_comp,C_comp]
    unfold t
    rw [mul_add,←mul_assoc,←C_mul,mul_inv_cancel₀ hd,map_one,one_mul,←C_mul,
      hu,map_neg,add_assoc,neg_add_cancel,add_zero]
  have hs := congrArg (fun P : Polynomial K => P.comp t) (shift_comp d b hk)
  simp only [comp_assoc,ht,comp_X] at hs
  rw [hs,hf,mul_comp,C_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  unfold t
  rw [add_sub_cancel_right,mul_pow,←C_pow,map_mul]
  ring
end Iris71.Gauss
end
end

/- IrisRadialDerive -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Finset
open scoped Classical
variable {k A L : Type} [CommRing k] [CommRing A] [CommRing L] [Algebra k A]
variable {δ : Derivation k A A} {F J a : A} {j i : ℕ} {φ : A →+* L}
def repeatD (δ : Derivation k A A) : ℕ → (A →ₗ[k] A)
  | 0 => LinearMap.id
  | j+1 => (repeatD δ j).comp δ.toLinearMap
theorem repeatD_succ (δ : Derivation k A A) (j : ℕ) (a : A) :
    repeatD δ (j+1) a = repeatD δ j (δ a) := by rfl
theorem repeatD_dvd (h : δ F = 0) (ha : F ∣ a) (j : ℕ) : F ∣ repeatD δ j a := by
  induction j generalizing a with
  | zero => exact ha
  | succ j ih =>
    rw [repeatD_succ]
    apply ih
    obtain ⟨b,rfl⟩ := ha
    rw [Derivation.leibniz,h,smul_eq_mul,smul_zero,add_zero]
    exact dvd_mul_right _ _
theorem repeatD_equal (δ : Derivation k A A) (h : φ J = 0) (a : A) (j : ℕ) :
    φ (repeatD δ j (a*J^j)) = φ a * (j.factorial : L) * (φ (δ J))^j := by
  induction j generalizing a with
  | zero => simp [repeatD]
  | succ j ih =>
    have e : δ (a*J^(j+1)) = (a*((j+1:ℕ):A)*δ J + J*δ a) * J^j := by
      rw [Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,
        smul_eq_mul,smul_eq_mul,nsmul_eq_mul,pow_succ]
      ring
    rw [repeatD_succ,e,ih,map_add,map_mul,map_mul,map_mul,map_natCast,h,zero_mul,
      add_zero,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring
theorem repeatD_high (δ : Derivation k A A) (h : φ J = 0) (a : A) (hl : j < i) :
    φ (repeatD δ j (a*J^i)) = 0 := by
  rw [show a*J^i = a*J^(i-j)*J^j by rw [mul_assoc,←pow_add,Nat.sub_add_cancel hl.le],
    repeatD_equal δ h,map_mul,map_pow,h,zero_pow (by omega : i-j ≠ 0),mul_zero,zero_mul,zero_mul]
theorem repeatD_shift (h : φ J = 0) (hf : φ F = 0) (hd : δ F = 0)
    {P : Polynomial A} (hl : ∀ i < j, F ∣ P.coeff i) :
    φ (repeatD δ j (P.eval J)) = φ (P.coeff j) * (j.factorial : L) * (φ (δ J))^j := by
  rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < P.natDegree+j+1),
    map_sum,map_sum,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · exact repeatD_equal δ h _ _
  intro i _ hi
  rcases lt_or_gt_of_ne hi with hm|hm
  · have hh := map_dvd φ (repeatD_dvd hd (dvd_mul_of_dvd_left (hl i hm) (J^i)) j)
    rwa [hf,zero_dvd_iff] at hh
  exact repeatD_high δ h _ hm
end Iris71.Gauss
end
end

/- IrisRadialTangent -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial
open scoped Classical
variable {D N F Q J : R} {k i j : ℕ}
theorem shift_lead {K : Type} [Field K] {b u d : K}
    {f g : Polynomial K} (hd : d ≠ 0) (hu : d*u = -b)
    (hf : f = (Polynomial.X-Polynomial.C u)^j*g)
    (hk : f.natDegree ≤ k) (hj : j ≤ k) :
    (∀ i < j, (shift k d b f).coeff i = 0) ∧
    (shift k d b f).coeff j = d^(k-j)*g.eval u := by
  rw [shift_factor hd hu hf hk]
  constructor
  · intro i hi
    rw [Polynomial.coeff_X_pow_mul',ite_eq_right hi.not_ge]
  rw [Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,mul_zero,
    zero_add,Polynomial.eval_C,inv_pow,←pow_sub₀ _ hd hj]
def eraseW : R →+* R := (Polynomial.evalRingHom 0).comp (unpack 2).toRingHom
theorem eraseW_free (hw : degreeOf 2 F = 0) : eraseW F = F := by
  change (unpack 2 F).eval 0 = _
  rw [unpack_free hw,Polynomial.eval_C]
theorem erased (F : R) : degreeOf 2 (eraseW F) = 0 := by
  change degreeOf 2 ((unpack 2 F).eval 0) = 0
  rw [←Polynomial.coeff_zero_eq_eval_zero,unpack_clean]
theorem shift_free (hd : degreeOf 2 D = 0) (hn : degreeOf 2 N = 0)
    (k : ℕ) (Q : R) (i : ℕ) : degreeOf 2 ((shift k D N (unpack 2 Q)).coeff i) = 0 := by
  have hm : (unpack 2 Q).map eraseW = unpack 2 Q := by
    ext j
    rw [Polynomial.coeff_map,eraseW_free (unpack_clean ..)]
  have he := erased ((shift k D N (unpack 2 Q)).coeff i)
  rwa [←Polynomial.coeff_map,shift_map,hm,eraseW_free hd,eraseW_free hn] at he
def tangent (F : R) : Derivation Ω R R :=
  pderiv 3 F • pderiv 4 - pderiv 4 F • pderiv 3
theorem tangent_apply (F Q : R) :
    tangent F Q = pderiv 3 F*pderiv 4 Q - pderiv 4 F*pderiv 3 Q := by
  simp only [tangent,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
theorem tangent_self (F : R) : tangent F F = 0 := by rw [tangent_apply,mul_comm,sub_self]
def graphPoint (F : R) (u : Root F) : R →+* Root F :=
  (Polynomial.evalRingHom u).comp (vertical F)
theorem graph_free (u : Root F) (hw : degreeOf 2 Q = 0) : graphPoint F u Q = residue F Q := by
  change (vertical F Q).eval u = _
  rw [vertical_free _ hw,Polynomial.eval_C]
theorem graph_self (u : Root F) (hw : degreeOf 2 F = 0) : graphPoint F u F = 0 := by
  rw [graph_free _ hw]
  exact AdjoinRoot.mk_self
theorem graph_vanish {u : Root F} (hd : degreeOf 2 D = 0) (hn : degreeOf 2 N = 0)
    (hu : residue F D * u = -residue F N) (he : J = D*MvPolynomial.X 2+N) :
    graphPoint F u J = 0 := by
  have hw : graphPoint F u (MvPolynomial.X 2) = u := by
    change ((unpack 2 (MvPolynomial.X 2)).map (residue F)).eval u = _
    rw [unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X,Polynomial.eval_X]
  rw [he,map_add,map_mul,graph_free _ hd,graph_free _ hn,hw,hu,neg_add_cancel]
end Iris71.Geo.Radial
end
end

/- IrisRadialLeading -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial
open scoped Classical
variable {D N F Q J : R} {k i j : ℕ} {G : Root F} {Q' : Polynomial (Root F)}
structure Law (F J N D : R) (G : Root F) : Prop where
  prime : Prime F
  free : degreeOf 2 F = 0
  shift : J = D*MvPolynomial.X 2+N
  top_free : degreeOf 2 N = 0
  bottom_free : degreeOf 2 D = 0
  bottom_ne : residue F D ≠ 0
  balance : Balance F N D (planeX F) (planeY F) (planeA F) (planeB F) G
theorem Law.irred (p : Law F J N D G) : Irreducible (plane F) :=
  (plane_prime p.prime p.free p.balance.positive).irreducible
theorem Law.at_zero (p : Law F J N D G) : graphPoint F G J = 0 :=
  graph_vanish p.bottom_free p.top_free p.balance.equation p.shift
theorem Law.leading (p : Law F J N D G) (hk : degreeOf 2 Q ≤ k)
    (hf : vertical F Q = (Polynomial.X-Polynomial.C G)^j*Q') (hj : j ≤ k) :
    graphPoint F G (repeatD (tangent F) j (D^k*Q)) =
    residue F D^(k-j)*Q'.eval G*(j.factorial : Root F)*(graphPoint F G (tangent F J))^j := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  let P := Gauss.shift k D N (unpack 2 Q)
  have hn := (unpack_degree 2 Q).trans hk
  have hv : (vertical F Q).natDegree ≤ k := Polynomial.natDegree_map_le.trans hn
  have hh := shift_lead p.bottom_ne p.balance.equation hf hv hj
  have he (i : ℕ) : residue F (P.coeff i) =
      (Gauss.shift k (residue F D) (residue F N) (vertical F Q)).coeff i := by
    rw [←Polynomial.coeff_map]
    unfold P
    rw [shift_map];rfl
  have hl (i : ℕ) (hi : i < j) : F ∣ P.coeff i := by
    apply residue_dvd p.prime p.free p.balance.positive (shift_free p.bottom_free p.top_free ..)
    rw [he,hh.1 i hi]
  have hp : P.eval J = D^k*Q := by
    rw [p.shift,shift_eval _ _ _ hn,unpack_at]
  rw [←hp,repeatD_shift p.at_zero (graph_self _ p.free) (tangent_self F) hl,
    graph_free _ (shift_free p.bottom_free p.top_free ..),he,hh.2]
end Iris71.Geo.Radial
end
end

/- IrisRadialLift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial
open scoped Classical
variable {D N F Q J : R} {G : Root F} {z : Fin 5 → Ω}
structure Regular (F J D : R) (z : Fin 5 → Ω) : Prop where
  first : aeval z F = 0
  second : aeval z J = 0
  active : aeval z D ≠ 0
  slope : aeval z (pderiv 1 F) ≠ 0
  det : aeval z (tangent F J) ≠ 0
variable {L : Type} [Field L] [Algebra Ω L] {χ : Scalar →ₐ[Ω] L}
variable {V : ValuationSubring L} {t : L} {τ : Root F →ₐ[Ω] L}
theorem graph_X (G : Root F) : graphPoint F G (MvPolynomial.X 2) = G := by
  change ((unpack 2 (MvPolynomial.X 2)).map (residue F)).eval G = _
  rw [unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X,Polynomial.eval_X]
theorem graph_eval (G : Root F) (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c) (Q : R) :
    τ (graphPoint F G Q) = aeval (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) Q := by
  have he (f : R) (hw : degreeOf 2 f = 0) :
      τ (graphPoint F G f) = aeval (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) f := by
    rw [graph_free _ hw,residue_eval χ τ ht,row_free _ _ _ _ hw]
  induction Q using MvPolynomial.induction_on with
  | C c => exact he _ (degreeOf_C ..)
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,hf]
    by_cases hi : i = 2
    · subst i; rw [graph_X,aeval_X];rfl
    rw [he _ (degreeOf_X_of_ne (Ne.symm hi))]
theorem Law.branch (p : Law F J N D G) (hz : Regular F J D z) (h : Chart χ V t (basePoint z))
    (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c)
    (hn : Near V t (τ (AdjoinRoot.root (plane F))) (algebraMap Ω L (z 1))) :
    Approx V t (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) z := by
  let u := τ (AdjoinRoot.root (plane F))
  let w := algebraMap Ω L (z 2)
  have h' : Approx V t (row χ u w) z := approx_row h hn
    (by rw [show w = algebraMap Ω L (z 2) from rfl,Near,sub_self];exact .zero _ _)
  have hj := h'.low hz.second
  have he : aeval (row χ u (τ G)) J = 0 := (graph_eval G ht J).symm.trans
    (by rw [p.at_zero,map_zero])
  rw [p.shift,map_add,map_mul,aeval_X] at hj he
  rw [row_free _ _ _ w p.bottom_free,row_free _ _ _ w p.top_free] at he
  change aeval (row χ u w) D * τ G + aeval (row χ u w) N = 0 at he
  change Multiple V t (aeval (row χ u w) D * w + aeval (row χ u w) N) at hj
  apply approx_row h hn
  apply (h'.live hz.active).cancel
  rw [mul_sub,eq_neg_of_add_eq_zero_left he,show -(aeval (row χ u w) N) -
    aeval (row χ u w) D*w = 0 - (aeval (row χ u w) D*w + aeval (row χ u w) N) by ring]
  exact (Multiple.zero _ _).minus hj
end Iris71.Geo.Radial
end
end

/- IrisRadialVisit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry
open scoped Classical
variable {D N F Q J : R} {G : Root F} {z : Fin 5 → Ω}
variable {Q' : Polynomial (Root F)} {j k m : ℕ}
theorem Law.visit (p : Law F J N D G) (hz : Regular F J D z)
    (hk : degreeOf 2 Q ≤ k) (hf : vertical F Q = (Polynomial.X-Polynomial.C G)^j*Q')
    (hj : j ≤ k) (hfact : (j.factorial : Ω) ≠ 0)
    (hw : repeatD (tangent F) j (D^k*Q) ∈ thick z m) (r : ℕ) :
    Visit (plane F) (residue F D ^ r * Q'.eval G) (basePoint z) (z 1) m := by
  intro L _ _ χ V t h
  obtain ⟨h₁,h₂⟩ := plane_visit p.free hz.first hz.slope h
  refine ⟨h₁,h₂,?_⟩
  intro τ ht hn
  have hb := p.branch hz h ht hn
  have hc := hb.order hw
  have hd := hb.live hz.active
  have hd' := (hb.eval D).bound hb.positive (hb.base _)
  have hj' := hb.live hz.det
  rw [←graph_eval G ht,p.leading hk hf hj,map_mul,map_mul,map_mul,map_pow,map_pow,
    map_natCast] at hc
  rw [←graph_eval G ht,graph_free _ p.bottom_free] at hd hd'
  rw [←graph_eval G ht] at hj'
  have hl : Live V (j.factorial : L) := by
    rw [←map_natCast (algebraMap Ω L)];exact live_base h.base hfact
  rw [map_mul,map_pow]
  apply Multiple.left _ (pow_mem hd' _)
  apply ((hd.pow (k-j)).mul (hl.mul (hj'.pow j))).cancel
  convert hc using 1
  ring
end Iris71.Geo.Radial
end
end

/- IrisRadialLoad -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical
open scoped Classical
variable {D F Q J : R} {z : Fin 5 → Ω}
variable {i j k m u s n : ℕ}
local notation "ordW" => WOrd (loadWeights u s) z
theorem Regular.lowest (hz : Regular F J D z) (hf : F ≠ 0) (u s : ℕ) :
    Atlas71.Multi.lowest (loadWeights u s) (around z F) ≤ s := by
  by_contra! hh
  have h : WOrd (loadWeights u s) z F (s+1) := (WOrd.iff_lowest hf).mpr hh
  have he (a : Fin 5) (ha : loadWeights u s a = s) : aeval z (pderiv a F) = 0 :=
    (h.partial a).vanish (by rw [ha];omega)
  apply hz.det
  rw [tangent_apply,map_sub,map_mul,map_mul,he 3 rfl,he 4 rfl,zero_mul,zero_mul,sub_zero]
theorem Regular.remove (hz : Regular F J D z) (hf : F ≠ 0) (h : ordW (F*Q) n) :
    ordW Q (n-s) := by
  by_cases hq : Q = 0
  · subst Q;exact WOrd.zero _ _ _
  rw [WOrd.iff_lowest (mul_ne_zero hf hq),map_mul,
    Atlas71.Multi.lowest_mul _ ((map_ne_zero_iff _ (around_injective z)).mpr hf)
      ((map_ne_zero_iff _ (around_injective z)).mpr hq)] at h
  rw [WOrd.iff_lowest hq]
  have := hz.lowest hf u s
  omega
theorem Regular.remove_pow (hz : Regular F J D z) (hf : F ≠ 0) (h : ordW (F^i*Q) n) :
    ordW Q (n-s*i) := by
  induction i generalizing n with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ',mul_assoc] at h
    exact (ih (hz.remove hf h)).lower (by rw [Nat.mul_succ];omega)
theorem order_left (A : R) (h : ordW Q n) : ordW (A*Q) n :=
  (WOrd.mul (f:=A) (t:=0) (fun _ _ => Nat.zero_le _) h).lower (by omega)
theorem order_tangent (F : R) (h : ordW Q n) : ordW (tangent F Q) (n-s) := by
  rw [tangent_apply,sub_eq_add_neg,←neg_mul]
  exact (order_left _ (h.partial 4)).add (order_left _ (h.partial 3))
theorem order_repeat (F : R) (h : ordW Q n) (j : ℕ) :
    ordW (repeatD (tangent F) j Q) (n-s*j) := by
  induction j generalizing n Q with
  | zero => simpa [repeatD] using h
  | succ j ih =>
    rw [repeatD_succ]
    exact (ih (order_tangent F h)).lower (by rw [Nat.mul_succ];omega)
theorem load_degree (hu : s ≤ u) (d : Fin 5 →₀ ℕ) :
    Finsupp.weight (loadWeights u s) d ≤ u*Finsupp.degree d := by
  rw [weight_formula]
  have hh : Finsupp.degree d = headSize d + tailSize d := by
    simp [Finsupp.degree_eq_sum,Fin.sum_univ_five,headSize,tailSize,add_assoc]
  rw [hh,mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _
theorem load_order (hu : s ≤ u) (h : ordW Q n) (hm : u*(m-1) < n) :
    Q ∈ thick z m := by
  rw [in_thick]
  intro d hd
  by_contra he
  have hl := (h d (mem_support_iff.mpr he)).trans (load_degree hu d)
  exact hm.not_ge (hl.trans (Nat.mul_le_mul_left _ (by omega)))
theorem Regular.order (hz : Regular F J D z) (hf : F ≠ 0) (hu : s ≤ u)
    (h : ordW (F^i*Q) n) (hm : s*(i+j)+u*(m-1) < n) (k : ℕ) :
    repeatD (tangent F) j (D^k*Q) ∈ thick z m := by
  apply load_order hu (order_repeat F (order_left _ (hz.remove_pow hf h)) j)
  rw [Nat.mul_add] at hm
  omega
end Iris71.Geo.Radial
end
end

/- IrisRadialSweep -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical
open scoped Classical
variable {D N F Q J : R} {G : Root F}
variable {i j k m n s u A B d w : ℕ}
def amount (w j : ℕ) := w / 2 - 2*j
def limits (x y a b d w A B j : ℕ) :=
  widths x y a b (d-j+(x-1)*amount w j) (w-2*j+(y-1)*amount w j)
    (A+a*amount w j) (B+b*amount w j)
theorem factorial_ne (hj : j < p7000) : (j.factorial : Ω) ≠ 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero (Flow.nat_ne (Nat.succ_pos _) hj) (ih (Nat.lt_of_succ_lt hj))
theorem normal_coeff {K : Type} [Field K] {f : Polynomial K} {v : K} (hn : f ≠ 0)
    (hk : f.natDegree ≤ k) (hj : f.rootMultiplicity v = j) :
    ∃ g : Polynomial K, f = (Polynomial.X - Polynomial.C v)^j*g ∧
      g.eval v ≠ 0 ∧ j+g.natDegree ≤ k := by
  subst j
  obtain ⟨g,hg,hn'⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn v
  refine ⟨g,hg,fun h => hn' (Polynomial.dvd_iff_isRoot.mpr h),?_⟩
  have he := hn
  rw [hg] at he
  conv at hk => lhs;rw [hg,Polynomial.natDegree_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he),
    Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  exact hk
theorem Law.sweep (p : Law F J N D G) (h : Dims Q d w A B) (hn : ¬F ∣ Q)
    (hsmall : w / 2 < p7000)
    (hj : (vertical F Q).rootMultiplicity G = j) (hu : s ≤ u)
    (hm : s*(i+j)+u*(m-1) < n) :
    ∃ f : MvPolynomial (Fin 3) Ω, f ≠ 0 ∧
      (∀ l, degreeOf l f ≤ limits (planeX F) (planeY F) (planeA F) (planeB F) d w A B j l) ∧
      ∀ z, Regular F J D z → WOrd (loadWeights u s) z (F^i*Q) n →
        f ∈ thick (basePoint z) m := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  have hv : vertical F Q ≠ 0 := fun h => hn (vertical_dvd p.prime p.free p.balance.positive h)
  have hd : degreeOf 2 Q ≤ d := MvPolynomial.degreeOf_le_iff.mpr fun e he => by
    have := (h e he).1
    omega
  have hk : (vertical F Q).natDegree ≤ min (w/2) d :=
    Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans (le_min h.bound hd))
  obtain ⟨q,hq,he,hq'⟩ := normal_coeff hv hk hj
  have hr := p.balance.cap h hq (by omega) (by omega)
    (show q.natDegree ≤ j + amount w j by unfold amount;omega)
  have hc := sweep_bound p.irred.ne_zero (plane_degree p.free) p.balance.ordered (plane_cap p.free) hr
  obtain ⟨f,hf,hd,ho⟩ := hc.eliminate (sweep_ne _ p.irred
    (mul_ne_zero (pow_ne_zero _ p.bottom_ne) he))
  refine ⟨f,hf,hd,?_⟩
  intro z hz hl
  exact ho _ _ (sweep_order p.irred.ne_zero (plane_cap p.free) hr
    (p.visit hz h.bound hq (by omega) (factorial_ne (by omega))
      (hz.order p.prime.ne_zero hu hl hm _) _))
end Iris71.Geo.Radial
end
end

/- IrisRadialCollapse -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Koala73.Geometry Flow
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "V₂" => MvPolynomial (Fin 2) Ω
variable {p m : ℕ} {f : MvPolynomial (Fin 3) Ω} {z : Fin 5 → Ω}
def baseSlots : Fin 3 → Fin 5 := ![0,3,4]
theorem base_inj : Function.Injective baseSlots := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
def collapse (p : ℕ) : V₃ →ₐ[Ω] V₂ :=
  aeval ![MvPolynomial.X 1,MvPolynomial.X 0,MvPolynomial.X 0^p]
theorem collapse_commute (p : ℕ) (f : V₃) :
    rename scalarSlots (collapse p f) = put Ω p (rename baseSlots f) := by
  have he : (rename (R:=Ω) scalarSlots).comp (collapse p) =
      (put Ω p).comp (rename baseSlots) := by
    ext i : 1
    rw [AlgHom.comp_apply,AlgHom.comp_apply,collapse,aeval_X,rename_X,put_X]
    fin_cases i <;> simp [baseSlots,scalarSlots]
  exact DFunLike.congr_fun he f
theorem collapse_bounds (hf : f ≠ 0) (ha : degreeOf 1 f < p) :
    collapse p f ≠ 0 ∧ degreeOf 0 (collapse p f) ≤ degreeOf 1 f+p*degreeOf 2 f ∧
      degreeOf 1 (collapse p f) ≤ degreeOf 0 f := by
  have h₀ := degreeOf_rename_of_injective (p:=f) base_inj 0
  have h₁ := degreeOf_rename_of_injective (p:=f) base_inj 1
  have h₂ := degreeOf_rename_of_injective (p:=f) base_inj 2
  have hn := (map_ne_zero_iff _ (rename_injective _ base_inj)).mpr hf
  refine ⟨?_,?_,?_⟩
  · intro hh
    exact put_ne hn (h₁.trans_lt ha) ((collapse_commute p f).symm.trans (by rw [hh,map_zero]))
  · rw [←degreeOf_rename_of_injective scalar_inj,collapse_commute,←h₁,←h₂]
    exact put_height _ _
  rw [←degreeOf_rename_of_injective scalar_inj,collapse_commute,←h₀]
  exact put_degree (by decide : scalarSlots 1 < 3) _ _
theorem collapse_eval (h : z 4 = z 3^p) (f : V₃) :
    aeval ![z 3,z 0] (collapse p f) = aeval (basePoint z) f := by
  have he : (aeval (R:=Ω) ![z 3,z 0]).comp (collapse p) = aeval (basePoint z) := by
    ext i : 1
    rw [AlgHom.comp_apply,collapse,aeval_X,aeval_X]
    fin_cases i <;> simp [basePoint,h]
  exact DFunLike.congr_fun he f
theorem collapse_order (h : z 4 = z 3^p) (hf : f ∈ thick (basePoint z) m) :
    collapse p f ∈ thick ![z 3,z 0] m := by
  have h₁ : (thick (basePoint z) 1).map (collapse p) ≤ thick ![z 3,z 0] 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap,thick_one,collapse_eval h]
    exact thick_one.mp hg
  have h₂ : (thick (basePoint z) m).map (collapse p) ≤ thick ![z 3,z 0] m := by
    rw [thick_eq_pow,thick_eq_pow ![z 3,z 0],Ideal.map_pow]
    exact Ideal.pow_right_mono (n:=m) h₁
  exact h₂ (Ideal.mem_map_of_mem _ hf)
end Iris71.Geo.Radial
end
end

/- IrisGaussCompar -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a u x y t : K} {g : Polynomial K} {m i : ℕ}
variable {ι : Type} {s : Finset ι} {p q : ι → K}
theorem Near.pow (h : Near V t u x) (hu : u ∈ V) (hx : x ∈ V) (i : ℕ) :
    Near V t (u^i) (x^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero,Near,sub_self];exact .zero _ _
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h (pow_mem hx _) hu
theorem Near.scale (h : Near V t u x) (ha : a ∈ V) : Near V t (a*u) (a*x) := by
  rw [Near,←mul_sub]
  exact Multiple.left h ha
theorem Near.total (h : ∀ i ∈ s, Near V t (p i) (q i)) :
    Near V t (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,Near,sub_self];exact .zero _ _
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem Near.product (h : ∀ i ∈ s, Near V t (p i) (q i)) (hp : ∀ i ∈ s, p i ∈ V)
    (hq : ∀ i ∈ s, q i ∈ V) :
    Near V t (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,Near,sub_self];exact .zero _ _
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have hh := ih (fun j hj => h j (mem_insert_of_mem hj))
      (fun j hj => hp j (mem_insert_of_mem hj)) (fun j hj => hq j (mem_insert_of_mem hj))
    exact (h i (mem_insert_self ..)).mul hh (hq i (mem_insert_self ..))
      (prod_mem fun j hj => hp j (mem_insert_of_mem hj))
theorem Normal.compare (h : Normal V u a) (hx : x ∈ V) (hg : Within V g)
    (hm : g.natDegree ≤ m) :
    Near V ((linear u a).eval x) (a^m*g.eval u) (a^m*g.eval x) := by
  have hn : Near V ((linear u a).eval x) (a*u) (a*x) := by
    refine ⟨-1,neg_mem V.one_mem,?_⟩
    rw [linear,eval_sub,eval_mul,eval_C,eval_X,eval_C];ring
  rw [eval_eq_sum_range (p:=g) u,eval_eq_sum_range (p:=g) x,mul_sum,mul_sum]
  apply Near.total
  intro i hi
  have hl : i ≤ m := (Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hm
  have he (v : K) : a^m*(g.coeff i*v^i) = a^(m-i)*g.coeff i*(a*v)^i := by
    rw [mul_pow]
    conv_lhs => rw [←Nat.sub_add_cancel hl,pow_add]
    ring
  rw [he,he]
  exact (hn.pow h.slot (mul_mem h.scale hx) i).scale (mul_mem (pow_mem h.scale _) (hg i))
theorem Normal.congruent (h : Normal V u a) (hx : x ∈ V) (hg : Within V g)
    (hm : g.natDegree ≤ m) (he : Multiple V t (g.eval x)) :
    ∃ c ∈ V, Near V t (a^m*g.eval u) ((linear u a).eval x*c) := by
  obtain ⟨c,hc,hc'⟩ := h.compare hx hg hm
  refine ⟨c,hc,?_⟩
  rw [Near,←hc',sub_sub_cancel]
  exact he.left (pow_mem h.scale _)
end Iris71.Gauss
end
end

/- IrisGaussMeet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {b x t : K} {f g : Polynomial K} {m : ℕ}
variable {ι : Type} {s : Finset ι} {p : ι → K}
theorem norm_meet (hf : f = C b * ∏ i ∈ s, (Polynomial.X-C (p i)))
    (hw : Within V f) (hg : Within V g) (hd : g.natDegree ≤ m) (hm : 0 < m)
    (hx : x ∈ V) (he : Multiple V t (f.eval x)) (he' : Multiple V t (g.eval x)) :
    Multiple V t (b^m * (∏ i ∈ s, g.eval (p i))) := by
  choose q hq using fun i => normal_exists V (p i)
  have h : ∀ i ∈ s, Normal V (p i) (q i) := fun i _ => hq i
  choose c hc hn using fun i => (hq i).congruent hx hg hd he'
  have hp := Near.product (s:=s) (fun i _ => hn i)
    (fun i _ => (hq i).evaluate hg hd)
    (fun i _ => mul_mem ((Within.linear (hq i)).value hx) (hc i))
  let r := b / ∏ i ∈ s, q i
  have hr : r ∈ V := Normal.scalar h hf hw
  rw [normalized_total (H:=fun i => g.eval (p i)) h]
  have hl := hp.scale (pow_mem hr m)
  rw [Near,prod_mul_distrib (f:=fun i => (linear (p i) (q i)).eval x)] at hl
  rw [product_normal h hf,eval_mul,eval_prod,eval_C] at he
  have he₁ := (he.right (pow_mem hr (m-1))).right (prod_mem (fun i (_ : i ∈ s) => hc i))
  have e : r^m * ((∏ i ∈ s, (linear (p i) (q i)).eval x) * ∏ i ∈ s, c i) =
      (∏ i ∈ s, (linear (p i) (q i)).eval x) * r * r^(m-1) * ∏ i ∈ s, c i := by
    rw [show r^m = r^(m-1)*r by rw [←pow_succ,Nat.sub_add_cancel hm]]
    ring
  rw [e] at hl
  simpa only [r,sub_add_cancel] using hl.sum he₁
end Iris71.Gauss
end
end
end Twice
