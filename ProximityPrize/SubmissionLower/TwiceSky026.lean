-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky025
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoSuccession -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial
local notation "v" => MvPolynomial.X
variable {J Z₀ : Ideal R} {F F' Q N D : R} {H : Raw} {n : ℕ}
theorem move_add (H K : Raw) : move (H+K) = move H + move K := by
  simp only [move,drift,slope,pderivX_add,map_add]
  ring
theorem move_C (c : BaseField) : move (C c) = C (dX c) := by
  simp [move,slope,drift,pderivX_C]
theorem move_X (i : Fin 5) : move (v i) =
    if i = 0 then v 1 else if i = 1 then 2*v 2 else 0 := by
  fin_cases i <;> simp [move,slope,drift,pderivX_X,pderiv_X]; ring
theorem move_power (n : ℕ) : move (v 3 ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero,← map_one C,move_C,dX_one,map_zero]
  | succ n ih => rw [pow_succ,move_mul,ih,move_X];norm_num
theorem move_put (n : ℕ) (H : Raw) :
    put BaseField n (move H) = move (put BaseField n H) := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [move_C,put_C,put_C,move_C]
  | add f g hf hg => rw [move_add,map_add,hf,hg,map_add,move_add]
  | mul_X f i hf =>
    rw [move_mul,map_add,map_mul,map_mul,hf,map_mul,move_mul]
    have hv : put BaseField n (move (v i)) = move (put BaseField n (v i)) := by
      fin_cases i <;> simp [put_X,move_X,move_power,map_ofNat]
    rw [hv]
theorem Lift.carries (l : Lift F' H) (hd : F' ∣ includeRaw H) (hf : F' ∣ put Ω n F) :
    includeRaw H ∣ put Ω n F := by
  obtain ⟨a,ha,he⟩ := l.proportional hd
  obtain ⟨k,hk⟩ := hf
  refine ⟨C a⁻¹*k,?_⟩
  rw [hk,he,mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
theorem Lift.passes (l : Lift F' H) (a : Probe Z₀ F Q N D)
    (hp : v 3 ^ n - v 4 ∈ J) (hf : F' ∣ put Ω n F) (hd : F' ∣ includeRaw H)
    (hh : includeRaw H ∈ J) (hq : Q ∉ J) : includeRaw (move H) ∉ J := by
  intro hv
  obtain ⟨W,t,hW⟩ := a.rule
  obtain ⟨k,hk⟩ := t.inherit n H (l.carries hd hf)
  apply hq
  rw [← put_mem hp]
  rcases hW with rfl|rfl
  · rw [← raw_put,hk,map_mul]
    exact J.mul_mem_right _ hh
  rw [← raw_put,move_put,hk,move_mul,map_add,map_mul,map_mul]
  exact J.add_mem (J.mul_mem_right _ hv) (J.mul_mem_right _ hh)
end Iris71.Geo.Flow
end
end

/- IrisGeoFoldSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial _root_.Twice.Atlas71 Atlas71.Multi Submodule
local notation "v" => MvPolynomial.X
local notation "Mon" => Fin 5 →₀ ℕ
variable {F J : R} {n : ℕ}
theorem put_ne (hf : F ≠ 0) (ha : planeA F < n) : put Ω n F ≠ 0 := by
  let q : R := v 3 ^ n - v 4
  have he : degreeOf 3 q = n := by
    have hx : degreeOf 3 (-(v 4 : R)) = 0 := by simp; exact degreeOf_X_of_ne (by decide)
    rw [show q = _ + _ from sub_eq_add_neg ..,
      degreeOf_add_eq_of_degreeOf_lt,degreeOf_X_self_pow]
    rw [hx,degreeOf_X_self_pow]
    exact (Nat.zero_le _).trans_lt ha
  intro h
  let I := Ideal.span {q}
  have hq : q ∈ I := Ideal.subset_span (Set.mem_singleton q)
  have hm : F ∈ I := (put_mem hq F).mp (by rw [h];exact I.zero_mem)
  have hd := var_dvd 3 (Ideal.mem_span_singleton.mp hm) hf
  exact ha.not_ge (he ▸ hd)
def relocate (n : ℕ) (m : Mon) : Mon :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) +
  Finsupp.single 3 (m 3+n*m 4)
theorem put_term (n : ℕ) (m : Mon) :
    put Ω n (monomial m 1) = monomial (relocate n m) 1 := by
  rw [five_term,five_term]
  simp only [map_mul,map_pow,put_X]
  simp [relocate,pow_add,pow_mul]
theorem put_support (n : ℕ) (F : R) {m : Mon} (hm : m ∈ (put Ω n F).support) :
    ∃ a ∈ F.support, relocate n a = m := by
  let T := restrictSupport Ω (relocate n '' (F.support : Set Mon))
  have he : restrictSupport Ω (F.support : Set Mon) ≤ T.comap (put Ω n).toLinearMap := by
    rw [restrictSupport_eq_span]
    apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change put Ω n (monomial a 1) ∈ T
    rw [put_term]
    apply (mem_restrictSupport_iff Ω).mpr
    intro b hb
    exact ⟨a,ha,by simpa using hb⟩
  have hx : put Ω n F ∈ T := he ((mem_restrictSupport_iff Ω).mpr (fun _ hx => hx))
  exact (mem_restrictSupport_iff Ω).mp hx hm
theorem put_free (F : R) (n : ℕ) : degreeOf 4 (put Ω n F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨a,_,rfl⟩ := put_support _ _ hm
  simp [relocate]
theorem put_degree {i : Fin 5} (hi : i < 3) (F : R) (n : ℕ) :
    degreeOf i (put Ω n F) ≤ degreeOf i F := by
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨a,ha,rfl⟩ := put_support _ _ hm
  have he : relocate n a i = a i := by fin_cases i <;> simp_all [relocate]
  rw [he]
  exact degreeOf_le_iff.mp le_rfl _ ha
theorem put_width (F : R) (n : ℕ) : planeX (put Ω n F) ≤ planeX F := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨a,ha,rfl⟩ := put_support _ _ hm
  have he : jetF slots (relocate n a) = jetF slots a := by
    change relocate n a 0 + relocate n a 1 + relocate n a 2 = a 0+a 1+a 2
    simp [relocate]
  rw [he]
  exact Finset.le_sup (f:=jetF slots) ha
theorem width_dvd (hh : F ∣ J) (hj : J ≠ 0) : planeX F ≤ planeX J := by
  obtain ⟨q,rfl⟩ := hh
  rw [planeX,planeX,wt,wt,sup_weight_mul_field _ (jetF_add slots)
    (left_ne_zero_of_mul hj) (right_ne_zero_of_mul hj)]
  exact Nat.le_add_right _ _
end Iris71.Geo.Flow
end
end

/- IrisGeoBranch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
local notation "v" => MvPolynomial.X
variable {J Z₀ : Ideal R} {F Q F' : R} {n d : ℕ}
def branchVar : Fin 3 → Fin 5 := ![0,1,3]
def pairVar : Fin 2 → Fin 5 := ![0,1]
local notation "π" => (rename branchVar : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
local notation "ι" => (rename pairVar : MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
structure Branch (J : Ideal R) (Q : R) : Prop where
  prime : Prime Q
  free : degreeOf 2 Q = 0
  omitted : degreeOf 4 Q = 0
  test : ∀ P : R, degreeOf 2 P = 0 → degreeOf 4 P = 0 → (P ∈ J ↔ Q ∣ P)
theorem Branch.mem (b : Branch J Q) : Q ∈ J := (b.test Q b.free b.omitted).mpr dvd_rfl
theorem Branch.xy (b : Branch J Q) : planeY Q ≤ planeX Q := by
  rw [← local_vertical b.free,← local_total b.free]
  exact Plane.vertical_le_total _
theorem branch_injective : Function.Injective branchVar := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
theorem branch_pre (hw : degreeOf 2 Q = 0) (ht : degreeOf 4 Q = 0) : ∃ f, π f = Q := by
  apply exists_rename_eq_of_vars_subset_range _ _ branch_injective
  intro i hi
  have hn := mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact (hn hw).elim
  · exact ⟨2,rfl⟩
  · exact (hn ht).elim
theorem branch_dim (hp : J.IsPrime) (hd : dim J = 2) (hi : J.comap ι = ⊥) :
    dim (J.comap π) = 2 := by
  let τ : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 3) Ω := rename Fin.castSucc
  have he : (π).comp τ = ι := by
    ext i
    rw [AlgHom.comp_apply,show τ (v i) = v (Fin.castSucc i) from rename_X ..,rename_X,rename_X]
    fin_cases i <;> rfl
  have hl := dim_pullback τ (hp.comap π)
  have hi' : (J.comap π).comap τ = ⊥ := by
    change J.comap ((π).comp τ) = ⊥
    exact (congrArg (fun q : MvPolynomial (Fin 2) Ω →ₐ[Ω] R => J.comap q) he).trans hi
  rw [hi',dim_zero_ideal,Fintype.card_fin] at hl
  exact ((dim_pullback π hp).trans hd.le).antisymm hl
theorem branch (hp : J.IsPrime) (hd : dim J = 2) (hi : J.comap ι = ⊥) :
    ∃ Q, Branch J Q := by
  obtain ⟨q,hq,he⟩ := prime_view hp branch_injective
    (show dim (J.comap π)+1 = Fintype.card (Fin 3) by rw [branch_dim hp hd hi,Fintype.card_fin])
  have hh (i : Fin 5) (hn : ∀ j, branchVar j ≠ i) : degreeOf i (π q) = 0 := by
    by_contra hu
    obtain ⟨j,_,hv⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hu)
    exact hn j hv
  refine ⟨π q,hq,hh 2 (by intro j;fin_cases j <;> decide),
    hh 4 (by intro j;fin_cases j <;> decide),?_⟩
  intro P hw ht
  obtain ⟨f,rfl⟩ := branch_pre hw ht
  change f ∈ J.comap π ↔ _
  rw [he,← pull_span branch_injective q,Ideal.mem_comap,Ideal.mem_span_singleton]
theorem Branch.specializes (b : Branch J Q) (h : v 3 ^ n - v 4 ∈ J)
    (hf : F ∈ J) (hw : degreeOf 2 F = 0) : Q ∣ put Ω n F :=
  (b.test _ (Nat.eq_zero_of_le_zero ((put_degree (by decide : (2 : Fin 5) < 3) F n).trans hw.le))
    (put_free _ _)).mp ((put_mem h F).mpr hf)
theorem Branch.widths (b : Branch J Q) (h : v 3 ^ n - v 4 ∈ J) (q : PlaneLaw Z₀ F d)
    (hl : Z₀ ≤ J) (ha : planeA F < n) : planeX Q ≤ planeX F ∧ planeY Q ≤ planeY F := by
  have hh := b.specializes h (hl q.mem) q.free
  have hn := put_ne q.prime.ne_zero ha
  exact ⟨(width_dvd hh hn).trans (put_width ..),
    (var_dvd 1 hh hn).trans (put_degree (by decide) _ _)⟩
end Iris71.Geo.Flow
end
end

/- IrisGeoSuccessor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {J Z₀ : Ideal R} {F Q N D F' : R} {n d : ℕ}
theorem Branch.successor (b : Branch J F') (h : v 3 ^ n - v 4 ∈ J)
    (q : PlaneLaw Z₀ F d) (hl : Z₀ ≤ J) (a : Probe Z₀ F Q N D)
    (hq : Q ∉ J) (hy : 0 < planeY F') :
    ∃ Q' N' D', Q' ∉ J ∧
      PolarData Q' N' D' (planeX F') (planeY F') (planeA F') 0 ∧
      ∀ (G : Decoders) (s z : K), aeval (point G s z) F' = 0 → aeval (point G s z) Q' = 0 := by
  obtain ⟨H,l⟩ := choose_lift b.prime.ne_zero
  have hb : Fits H (planeX F') (planeY F') (planeA F') 0 := by
    have hh := l.fits b.free
    rw [planeB,b.omitted] at hh
    exact hh
  by_cases hh : includeRaw H ∈ J
  · have he : degreeOf 4 H = 0 :=
      Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun _ hm => (hb _ hm).2.2.2.2))
    have hd := (b.test _ ((raw_var 2 H).trans hb.free) ((raw_var 4 H).trans he)).mp hh
    exact ⟨_,_,_,l.passes a h (b.specializes h (hl q.mem) q.free) hd hh hq,
      hb.polar b.xy hy,fun G s z hf => by rw [raw_eval,move_eval _ _ _ _ hb.free,
        l.zeros G s z hf,dX_zero,map_zero]⟩
  exact ⟨_,_,_,hh,hb.direct b.xy hy,fun G s z hf => by rw [raw_eval,l.zeros G s z hf,map_zero]⟩
end Iris71.Geo.Flow
end
end

/- IrisGeoOneSeed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable {J : Ideal R} {F : R} {A : Triple (Generic 1)}
theorem putS_degree (i : Fin 4) (F : R) :
    degreeOf i (generic slotsS Ω F) = degreeOf (slotsS (.inl i)) F := by
  rw [degreeOf_eq_sup,degreeOf_eq_sup]
  exact wt_generic slotsS (fun m => m i) F
theorem Branch.remove (q : Branch J F) : ∃ A : Triple (Generic 1), toFour A = generic slotsS Ω F := by
  apply exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 3)
  intro i hi
  have hh := mem_vars_iff_degreeOf_ne_zero.mp hi
  rw [putS_degree] at hh
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  exact (hh q.omitted).elim
theorem from_four (h : toFour A = generic slotsS Ω F) (i : Fin 3) :
    degreeOf i A = degreeOf (slotsS (.inl i.castSucc)) F := by
  rw [← putS_degree,← h,degreeOf_rename_of_injective (Fin.castSucc_injective 3)]
theorem from_four_width (h : toFour A = generic slotsS Ω F) :
    wt (fun m => m 0+m 1+m 2) A = planeX F := by
  have he : wt (fun m => m 0+m 1+m 2) (generic slotsS Ω F) = planeX F :=
    wt_generic slotsS _ _
  rw [← he,← h,wt,wt,support_rename_of_injective (Fin.castSucc_injective 3),Finset.sup_image]
  symm
  apply Finset.sup_congr rfl
  intro a _
  change Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 0)+
    Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 1)+
    Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 2) = _
  rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3),
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3),
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3)]
theorem from_four_prime (h : Prime (toFour A)) : Prime A := by
  have hr (B C : Triple (Generic 1)) (hd : toFour B ∣ toFour C) : B ∣ C := by
    have he := pull_span (K:=Generic 1) (Fin.castSucc_injective 3) B
    rw [← Ideal.mem_span_singleton,← he]
    exact Ideal.mem_span_singleton.mpr hd
  refine ⟨fun hz => h.ne_zero (by rw [hz,map_zero]),fun hu => h.not_isUnit (hu.map _),?_⟩
  intro a b hab
  have ht := map_dvd (toFour) hab
  rw [map_mul] at ht
  exact (h.dvd_or_dvd ht).imp (hr _ _) (hr _ _)
theorem Branch.over (q : Branch J F) (hp : J.IsPrime) (hs : Nonconstant J 3) :
    ∃ P : Biv, Prime P ∧ P.natDegree = planeY F ∧ Plane.total P = planeX F ∧
      toFour (insertUV (Generic 1) P) = generic slotsS Ω F := by
  obtain ⟨A,ha⟩ := q.remove
  have hw : degreeOf 2 A = 0 := (from_four ha 2).trans q.free
  have hh : Ideal.span {F} ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr q.mem)
  have hi : independent slotsS (Ideal.span {F}) := by
    apply bot_unique
    exact (Ideal.comap_mono hh).trans (show _ = ⊥ from independent_slotsS hp hs).le
  have hm := (generic_prime slotsS ((Ideal.span_singleton_prime q.prime.ne_zero).mpr q.prime) hi).1
  rw [Ideal.map_span,Set.image_singleton,← ha] at hm
  have hn := (map_ne_zero_iff _ (generic_injective slotsS Ω)).mpr q.prime.ne_zero
  rw [← ha] at hn
  refine ⟨takeUV (Generic 1) A,Plane.take_prime hw (from_four_prime
    ((Ideal.span_singleton_prime hn).mp hm)),?_,?_,?_⟩
  · rw [Plane.uv_vert hw];exact from_four ha 1
  · rw [Plane.uv_total hw];exact from_four_width ha
  · rw [Plane.insert_take hw,ha]
end Iris71.Geo.Flow
end
end

/- IrisGeoBranchRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule MvPolynomial _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable {J : Ideal R} {F : R} {P : Biv} {k : Bool} {n d w : ℕ}
theorem line_projection_le (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (k : Bool) : lineN (projected k J) ≤ lineN J := by
  have hd' := projected_line hp hd hs k
  have hl : ProperList [S] := by simpa [ProperList] using S_good
  obtain ⟨e,he,hu⟩ := projection_degree hp (mask k) (hd.trans hd'.symm)
  have hh := hu [S] hl hd'.le
  rw [List.map_cons,List.map_nil,mask_carry_S] at hh
  exact (le_mul_of_one_le_left (lineN_nn hd'.le) (show (1:ℚ) ≤ e by exact_mod_cast he)).trans_eq hh.symm
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E}
theorem Fibre.adjoin_pair (hf : Fibre (projected k J) f) (he : pEquation ∈ J) :
    Algebra.adjoin (Generic 1) ({f (v 0),f (v 1)} : Set E) = ⊤ := by
  have hz : f (v 2) = 0 := by
    rw [← hf.vanish,projected,Ideal.mem_comap,mask,aeval_X]
    exact J.zero_mem
  have ht (n : ℕ) (h : v 3 ^ n - v 4 ∈ projected k J) :
      f (v 4) ∈ Algebra.adjoin (Generic 1) ({f (v 0),f (v 1)} : Set E) := by
    rw [hf.vanish,map_sub,map_pow,sub_eq_zero,hf.seed] at h
    rw [← h,← map_pow]
    exact Subalgebra.algebraMap_mem _ _
  apply top_unique
  intro x _
  obtain ⟨q,rfl⟩ := hf.full x
  have hm : aeval ![f (v 0),f (v 1),f (v 2),f (v 4)] q ∈
      Algebra.adjoin (Generic 1) (Set.range ![f (v 0),f (v 1),f (v 2),f (v 4)]) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨q,rfl⟩
  refine Algebra.adjoin_le (s:=Set.range ![f (v 0),f (v 1),f (v 2),f (v 4)]) ?_ hm
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)
  · rw [hz];exact zero_mem _
  exact ht p7000 (projected_graph he k)
def fibrePoint (f : R →ₐ[Ω] E) : Quad →ₐ[Generic 1] E :=
  aeval ![f (v 0),f (v 1),f (v 2),f (v 4)]
theorem Fibre.read (hf : Fibre J f) (F : R) : fibrePoint f (generic slotsS Ω F) = f F := by
  have he : ((fibrePoint f).restrictScalars Ω).comp (generic slotsS Ω) = f := by
    ext i
    rw [AlgHom.comp_apply]
    obtain ⟨j,rfl⟩ := slotsS.surjective i
    cases j with
    | inl j =>
      change fibrePoint f (generic slotsS Ω _) = _
      rw [generic_left,fibrePoint,aeval_X]
      fin_cases j <;> rfl
    | inr j =>
      change fibrePoint f (generic slotsS Ω (seedPoly slotsS Ω j)) = _
      rw [generic_right,AlgHom.commutes]
      rw [Subsingleton.elim j (0:Fin 1)]
      exact hf.seed.symm
  exact DFunLike.congr_fun he F
theorem Fibre.plane_zero (hf : Fibre (projected true J) f) (hF : F ∈ J)
    (hw : degreeOf 2 F = 0)
    (ha : toFour (insertUV (Generic 1) P) = generic slotsS Ω F) :
    Polynomial.aevalAeval (f (v 0)) (f (v 1)) P = 0 := by
  have he : ((fibrePoint f).comp (toFour)).comp (insertUV (Generic 1)) =
      Polynomial.aevalAeval (f (v 0)) (f (v 1)) := by
    apply (Polynomial.aevalAevalEquiv (Generic 1) E).symm.injective
    simp only [Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,insertUV,
      Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,rename_X,fibrePoint,aeval_X]
    rfl
  rw [← he,AlgHom.comp_apply,AlgHom.comp_apply,ha,hf.read,← hf.vanish,
    projected,Ideal.mem_comap,free_mask hw]
  exact hF
theorem lift_plane (f : R →ₐ[Ω] E) :
    Plane.support (Generic 1) (f (v 0)) (f (v 1)) d w ≤ lifted f d w := by
  apply span_le.mpr
  rintro _ ⟨i,j,hd,hw,rfl⟩
  apply subset_span
  refine ⟨v 0^i*v 1^j,?_,by simp⟩
  simpa only [pow_zero,mul_one] using! frame_mem (d:=d) (w:=w) (a:=i) (b:=j)
    (c:=0) (by omega) (by omega)
end Iris71.Geo
end
end

/- IrisLinkPolar -/
section
namespace Iris71.Link
open Plane
def c (θ : ℚ) := θ^2/2
def jet (θ S «X» : ℚ) := c θ*(S-«X»/2)+a θ*«X»
def high (θ G : ℚ) := max (max ((2*G-1)/c θ) (G^2/(a θ)^2+1/(2*a θ))) (G/(2*θ*a θ))
def low (θ x : ℚ) := max (θ/c θ) ((fee θ x 1+(1-θ)/2)/a θ)
structure Index (S «X» : ℚ) : Prop where
  pos : 0 ≤ «X»
  cap : «X» ≤ 2*S
variable {S «X» θ G m n W u v x y U L l w D : ℚ}
theorem c_pos (h : Slope θ) : 0 < c θ := by
  have := h.pos
  unfold c
  positivity
theorem Index.base (h : Index S «X») : 0 ≤ S-«X»/2 := by linarith only [h.cap]
theorem Index.nonneg (h : Index S «X») : 0 ≤ S := by linarith only [h.cap,h.pos]
theorem Index.jet_ge (h : Index S «X») (hθ : Slope θ) : a θ*«X» ≤ jet θ S «X» :=
  le_add_of_nonneg_left (mul_nonneg (c_pos hθ).le h.base)
theorem Index.jet_nn (h : Index S «X») (hθ : Slope θ) : 0 ≤ jet θ S «X» :=
  (mul_nonneg hθ.ap.le h.pos).trans (h.jet_ge hθ)
theorem Index.factor (h : Index S «X») (hθ : Slope θ)
    (hu : u/c θ ≤ W) (hv : v/a θ ≤ W) :
    u*(S-«X»/2)+v*«X» ≤ W * jet θ S «X» := by
  have hu' := (div_le_iff₀ (c_pos hθ)).mp hu
  have hv' := (div_le_iff₀ hθ.ap).mp hv
  unfold jet
  linarith only [mul_le_mul_of_nonneg_right hu' h.base,mul_le_mul_of_nonneg_right hv' h.pos]
theorem high_pos (hθ : Slope θ) (G : ℚ) : 0 < high θ G := by
  have hh := hθ.ap
  exact lt_of_lt_of_le (show 0 < G^2/(a θ)^2+1/(2*a θ) by positivity)
    ((le_max_right _ _).trans (le_max_left _ _))
theorem high_bound (h : Index S «X») (hθ : Slope θ) (hn : 1 ≤ n) (hm : n ≤ m)
    (hg : fee θ m n ≤ G) :
    «X»*(4*m*n-2*n^2-n+1)+(2*n-1)*S ≤ high θ G * jet θ S «X» := by
  have hf := hθ.le_fee hm
  have h₁ : (2*n-1)/c θ ≤ high θ G := by
    apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
    exact div_le_div_of_nonneg_right (by linarith only [hf,hg]) (c_pos hθ).le
  have hs : (fee θ m n)^2 ≤ G^2 := by
    have hp : 0 ≤ fee θ m n := by linarith only [hn,hf]
    gcongr
  have hq := (area_square θ m n).trans hs
  have h₂ : (4*m*n-2*n^2+1/2)/a θ ≤ high θ G := by
    apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
    have ha := hθ.ap
    field_simp
    unfold area at hq
    linarith only [hq]
  linarith only [h.factor hθ h₁ h₂]
theorem scalar_bound (h : Index S «X») (hθ : Slope θ)
    (hg : θ*m ≤ G) :
    «X»*m/2 ≤ high θ G * jet θ S «X» := by
  have hp := high_pos hθ G
  have h₁ : 0 / c θ ≤ high θ G := by simpa using hp.le
  have h₂ : (m/2)/a θ ≤ high θ G := by
    apply le_trans _ (le_max_right _ _)
    have ha := hθ.ap
    have ht := hθ.pos
    field_simp
    linarith only [hg]
  linarith only [h.factor hθ h₁ h₂]
theorem height_bound (h : Index S «X») (hθ : Slope θ) (hn : 1 ≤ n) (hm : n ≤ m)
    (hg : fee θ m n ≤ G) (hx : x ≤ m) (hy : y ≤ n)
    (hu : U ≤ «X»*(y+1+n)/2) (hl : L ≤ S+«X»*(x-1+m)/2) :
    (2*m-2*n)*U+(2*n-1)*L ≤ high θ G * jet θ S «X» := by
  have hu' : U ≤ «X»*(2*n+1)/2 :=
    hu.trans (by linarith only [mul_le_mul_of_nonneg_left hy h.pos])
  have hl' : L ≤ S+«X»*(2*m-1)/2 :=
    hl.trans (by linarith only [mul_le_mul_of_nonneg_left hx h.pos])
  apply le_trans _ (high_bound h hθ hn hm hg)
  linarith only [mul_le_mul_of_nonneg_left hu' (show 0 ≤ 2*m-2*n by linarith only [hm]),
    mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2*n-1 by linarith only [hn]),
    mul_nonneg h.pos (show 0 ≤ n+1/2 by linarith only [hn])]
theorem low_bound (h : Index S «X») (hθ : Slope θ) (hu : U ≤ 3*«X»/2)
    (hl : L ≤ S+«X»*(2*x-1)/2) :
    (1-θ)*U+θ*L ≤ low θ x * jet θ S «X» := by
  have h₁ : θ/c θ ≤ low θ x := le_max_left _ _
  have h₂ : (fee θ x 1+(1-θ)/2)/a θ ≤ low θ x := le_max_right _ _
  have hh := h.factor hθ h₁ h₂
  unfold fee at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hθ.lt.le),
    mul_le_mul_of_nonneg_left hl hθ.pos.le]
theorem plane_bound (hU : 0 ≤ U) (hL : U ≤ L)
    (hl : l ≤ D) (hw : w ≤ θ*D) :
    (l-w)*U+w*L ≤ D*((1-θ)*U+θ*L) := by
  linarith only [mul_le_mul_of_nonneg_right hl hU,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hL)]
end Iris71.Link
end

/- IrisLinkCut -/
section
namespace Iris71.Link
open Plane
structure Mixed (S «X» α x y U L : ℚ) : Prop where
  positive : 0 ≤ α
  lower : 0 ≤ U
  upper : U ≤ L
  static : Index S «X»
  u : U ≤ α*«X»*(2*y+1)/2
  line : L ≤ α*(S+«X»*(2*x-1)/2)
variable {S «X» α d e k θ G m n x y U L l w D : ℚ}
theorem mixed_of_seed (ha : 0 ≤ α) (hi : Index S «X») (hk : 2*k ≤ «X»)
    (he : d*e = α*k) (hy : 0 ≤ y) (hx : 0 ≤ x) (hu : 0 ≤ U) (hl : U ≤ L)
    (hu' : U ≤ α*«X»*(y+1)/2 + e*d*y)
    (hl' : L ≤ α*(S+«X»*(x-1)/2) + e*d*x) :
    Mixed S «X» α x y U L := by
  have h₁ : 2*e*d ≤ α*«X» := by linarith only [he,mul_le_mul_of_nonneg_left hk ha]
  exact ⟨ha,hu,hl,hi,by linarith only [hu',mul_le_mul_of_nonneg_right h₁ hy],
    by linarith only [hl',mul_le_mul_of_nonneg_right h₁ hx]⟩
theorem Mixed.high_charge (h : Mixed S «X» α x y U L) (hθ : Slope θ)
    (hn : 1 ≤ n) (hm : n ≤ m) (hx : x ≤ m) (hy : y ≤ n) (hg : fee θ m n ≤ G) :
    (2*m-2*n)*U+(2*n-1)*L ≤ α*(high θ G * jet θ S «X») := by
  have hx₀ := h.static.pos
  have hu : «X»*(2*y+1)/2 ≤ «X»*(y+1+n)/2 := by
    linarith only [mul_le_mul_of_nonneg_left hy hx₀]
  have hl : S+«X»*(2*x-1)/2 ≤ S+«X»*(x-1+m)/2 := by
    linarith only [mul_le_mul_of_nonneg_left hx hx₀]
  have hh := height_bound h.static hθ hn hm hg hx hy hu hl
  linarith only [mul_le_mul_of_nonneg_left hh h.positive,
    mul_le_mul_of_nonneg_left h.u (show 0 ≤ 2*m-2*n by linarith only [hm]),
    mul_le_mul_of_nonneg_left h.line (show 0 ≤ 2*n-1 by linarith only [hn])]
theorem Mixed.low_charge (h : Mixed S «X» α x 1 U L) (hθ : Slope θ)
    (hl : l ≤ D) (hw : w ≤ θ*D) (hd : 0 ≤ D) :
    (l-w)*U+w*L ≤ D*(α*(low θ x * jet θ S «X»)) := by
  apply le_trans (plane_bound h.lower h.upper hl hw)
  apply mul_le_mul_of_nonneg_left _ hd
  have hh := low_bound h.static hθ (le_refl (3*«X»/2)) (le_refl (S+«X»*(2*x-1)/2))
  linarith only [mul_le_mul_of_nonneg_left hh h.positive,
    mul_le_mul_of_nonneg_left h.u (sub_nonneg.mpr hθ.lt.le),
    mul_le_mul_of_nonneg_left h.line hθ.pos.le]
theorem Mixed.value_charge (h : Mixed S «X» α x 1 U L) (hθ : Slope θ) (hd : 0 ≤ D) :
    D*U ≤ α*((3*D/2)/a θ * jet θ S «X») := by
  have hh := (div_le_iff₀ hθ.ap).mpr (show 3*D/2 ≤ (3*D/2)/a θ * a θ by
    rw [div_mul_cancel₀ _ hθ.ap.ne'])
  have hh' := mul_le_mul_of_nonneg_left (h.static.jet_ge hθ)
    (show 0 ≤ (3*D/2)/a θ by have := hθ.ap; positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ hθ.ap.ne'] at hh'
  linarith only [mul_le_mul_of_nonneg_left hh' h.positive,mul_le_mul_of_nonneg_left h.u hd]
def weight (B R l w : ℚ) := l*B+w*(R-B)
def factor (θ B R : ℚ) := max R (B/θ)
theorem high_weight {B R : ℚ} (hθ : Slope θ) (hb : 0 ≤ B) (hr : B ≤ R)
    (hl : l ≤ 2*m) (hw : w ≤ 2*n) (hm : n ≤ m) (hn : 0 ≤ n)
    (hg : fee θ m n ≤ G) :
    weight B R l w ≤ 2*G*factor θ B R := by
  have h₁ : R ≤ factor θ B R := le_max_left _ _
  have h₂ : B ≤ factor θ B R * θ :=
    (div_le_iff₀ hθ.pos).mp (le_max_right _ _)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hm)
  have h₄ := mul_le_mul_of_nonneg_right h₁ hn
  have h₅ := mul_le_mul_of_nonneg_right hg ((hb.trans hr).trans h₁)
  unfold weight
  unfold fee at h₅
  linarith only [h₃,h₄,h₅,mul_le_mul_of_nonneg_right hl hb,
    mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hr)]
theorem low_weight {B R : ℚ} (hb : 0 ≤ B) (hr : B ≤ R)
    (hl : l ≤ D) (hw : w ≤ θ*D) :
    weight B R l w ≤ D*(B+θ*(R-B)) := by
  unfold weight
  linarith only [mul_le_mul_of_nonneg_right hl hb,
    mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hr)]
end Iris71.Link
end

/- IrisPlaneDirectBox -/
section
set_option maxHeartbeats 1250000
namespace Iris71.Plane
structure DirectBox (x y j m n : ℚ) : Prop where
  one : 1 ≤ y
  order : y ≤ x
  horizontal : x ≤ m
  vertical : y ≤ n
  more : n ≤ m
  size : j ≤ (x-y)*n + (y+1)*m
variable {x y j m n l w : ℚ}
theorem DirectBox.fill (q : DirectBox x y j m n) (hl : l+1 = 2*m) (hw : w+1 = 2*n) :
    j+2*x*y < l*y+w*(x-y)+y^2+2*x+y := by
  linarith only [q.size,q.one,mul_nonneg (sub_nonneg.mpr q.horizontal) (sub_nonneg.mpr q.one),
    mul_nonneg (sub_nonneg.mpr q.vertical) (sub_nonneg.mpr q.order),
    congrArg (· *y) hl,congrArg (· *(x-y)) hw]
theorem DirectBox.narrow (q : DirectBox x y j m n) (hl : l+1 = 2*m) (hw : w+x = l+1+y) :
    j+2*x*y < l*y+w*(x-y)+y^2+2*x+y := by
  have hx := q.one.trans q.order
  linarith only [q.size,hx,mul_nonneg (sub_nonneg.mpr q.horizontal) (sub_nonneg.mpr hx),
    mul_nonneg (sub_nonneg.mpr q.more) (sub_nonneg.mpr q.order),
    congrArg (· *x) hl,congrArg (· *(x-y)) hw]
theorem DirectBox.caps {x y j M N : ℕ} (q : DirectBox x y j m n)
    (hM : (M:ℚ) = 2*m) (hN : (N:ℚ) = 2*n) :
    ∃ l w : ℕ, 1 ≤ l ∧ w ≤ l ∧ (l:ℚ)+1 = 2*m ∧ (w:ℚ)+1 ≤ 2*n ∧ Fits x y j l w := by
  have hxy : y ≤ x := by exact_mod_cast q.order
  have hx : 2*x ≤ M := by exact_mod_cast (show 2*(x:ℚ) ≤ M by linarith only [q.horizontal,hM])
  have hy : 2*y ≤ N := by exact_mod_cast (show 2*(y:ℚ) ≤ N by linarith only [q.vertical,hN])
  have hp : 1 ≤ y := by exact_mod_cast q.one
  have hn : N ≤ M := by exact_mod_cast (show (N:ℚ) ≤ M by linarith only [q.more,hM,hN])
  let l := M-1
  let w := min (N-1) (l+1+y-x)
  have hl : (l:ℚ)+1 = 2*m := by rw [← hM];exact_mod_cast (show l+1=M by omega)
  have hw : (w:ℚ)+1 ≤ 2*n := by rw [← hN];exact_mod_cast (show w+1≤N by omega)
  refine ⟨l,w,by omega,by omega,hl,hw,by omega,by omega,?_⟩
  apply (Nat.cast_lt (α := ℚ)).mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,
    Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hxy,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat]
  by_cases he : w+1 = N
  · apply q.fill hl
    rw [← hN];exact_mod_cast he
  apply q.narrow hl
  exact_mod_cast (show w+x = l+1+y by omega)
end Iris71.Plane
end

/- IrisGeoDirectLine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h l w M N : ℕ} {x m n g η : ℚ}
theorem direct_weight (ht : Tuning P h) (hc : Frame P η)
    (hm : n ≤ m) (hn : 0 ≤ n) (hg : Plane.fee θ m n ≤ g)
    (hl : (l:ℚ) ≤ 2*m) (hw : (w:ℚ) ≤ 2*n) :
    ((9920+h:ℕ):ℚ)*l+122920*w ≤ P.L₂*g := by
  have hu := Link.high_weight (R:=122920+P.L₀) Dual.slope (Nat.cast_nonneg P.L₀)
    (by linarith) hl hw hm hn hg
  have hg' := hn.trans ((Dual.slope.le_fee hm).trans hg)
  have hy := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℚ)).mpr ht.value) (Nat.cast_nonneg l)
  unfold Link.weight Link.factor at hu
  linarith only [hu,hy,mul_le_mul_of_nonneg_right hc.high hg']
theorem line_pair_le (hd : dim J ≤ 1) : mixed J [axisU] ≤ mixed J [frame 1 1] :=
  mixed_mono (l:=[]) (by simp [ProperList]) hd axisU_good (frame_good ..)
    (axisU_in.trans (frame_order le_rfl (by decide)))
theorem direct_caps (hd : dim J ≤ 1) (hl : (l:ℚ)+1 = 2*m) (hw : (w:ℚ)+1 ≤ 2*n) :
    ((l:ℚ)-w)*mixed J [axisU]+w*mixed J [frame 1 1] ≤
      (2*m-2*n)*mixed J [axisU]+(2*n-1)*mixed J [frame 1 1] := by
  linarith only [congrArg (· *mixed J [axisU]) hl,mul_nonneg (sub_nonneg.mpr hw)
    (sub_nonneg.mpr (line_pair_le hd))]
theorem Flow.Branch.line_bill (q : Flow.Branch C F) (hp : C.IsPrime)
    (hs : Nonconstant C 3) (hl : C ≤ J) (hj : J.IsPrime) (hd : dim J = 1)
    (he : pEquation ∈ J) (hs' : Nonconstant J 3) (hu : Nonconstant J 0) (hn : lineN J < p7000)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hc : Frame P η) (hg : Plane.fee θ m n ≤ g) (hM : (M:ℚ) = 2*m) (hN : (N:ℚ) = 2*n)
    (hb : Plane.DirectBox (planeX F) (planeY F) (lineN J) m n) :
    reciprocal (P.L₂*g) * Γ.card ≤
      (2*m-2*n)*mixed J [axisU]+(2*n-1)*mixed J [frame 1 1] := by
  obtain ⟨A,hA,hy,hx,ha⟩ := q.over hp hs
  apply via_line hj hd hs'
  intro E _ _ _ _ _ f hf
  apply via_line (show (projected true J).IsPrime from hj.comap _)
    (projected_line hj hd hs' true) (projected_varies hs' true)
  intro E' _ _ _ _ _ f' hf'
  have b : Plane.DirectBox (Plane.total A) A.natDegree (finrank (Generic 1) E') m n := by
    rw [hx,hy,← hf'.degree]
    exact ⟨hb.one,hb.order,hb.horizontal,hb.vertical,hb.more,(line_projection_le hj hd hs' true).trans hb.size⟩
  obtain ⟨l,w,hl₀,hw₀,hl₁,hw₁,hfit⟩ := b.caps hM hN
  have hv : 0 < A.natDegree := by exact_mod_cast (show (0:ℚ) < A.natDegree from lt_of_lt_of_le (by norm_num) b.one)
  have hr := hfit.span hA (hf'.plane_zero (hl q.mem) q.free ha) hv (hf'.adjoin_pair he)
  have htop : lifted f' l w = ⊤ := top_unique (hr.ge.trans (lift_plane f'))
  have hn₀ : 0 ≤ n := (Nat.cast_nonneg _).trans hb.vertical
  have hx := direct_weight (l:=l) (w:=w) ht hc hb.more hn₀ hg
    (by linarith only [hl₁]) (by linarith only [hw₁])
  have hs₀ := hf.flat_span (d:=l) (w:=w) hf' htop
  simp only [flatCaps,ite_true] at hs₀
  have hbill := hf.slab_weighted (w:=w) (d:=l) (x:=P.L₂*g) hd.le hu hz pk ht hΓ hn hw₀ hl₀ hx hs₀
  exact hbill.trans (direct_caps hd.le hl₁ hw₁)
end Iris71.Geo
end
end

/- IrisGeoDirectCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F Q N D : R} {P : Phase} {s : K}
variable {a b x y : ℕ} {m n g η u l : ℚ}
theorem first_square (hp : C.IsPrime) (hd : dim C = 2) (hs : Nonconstant C 3) :
    mixed C [S,S] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  let J := C.map (generic slotsS Ω)
  have hm := generic_dimension slotsS hp (independent_slotsS hp hs)
  have hj : dim J ≤ 1 := by
    rw [hd,Fintype.card_fin] at hm
    unfold J
    omega
  have he := mixed_pow (l:=[]) (by simp [ProperList]) hj
    (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [mixed_slotsS hp hs (l:=[S]) (by simpa [ProperList] using S_good) (by simp [hd]),
    List.map_cons,List.map_nil,S_image]
  exact he
structure SpanBudget (C : Ideal R) (m n : ℚ) : Prop where
  prime : C.IsPrime
  size : dim C = 2
  seed : Nonconstant C 3
  graph : pEquation ∈ C
  value : mixed C [axisU,S] ≤ n
  jets : mixed C [frame 2 2,S] ≤ 2*m
  order : n ≤ m
theorem SpanBudget.lower (b : SpanBudget C m n) : 0 ≤ mixed C [axisU,S] :=
  mixed_nonneg ((show ProperList [S] by simpa [ProperList] using S_good).cons axisU_good) b.size.le
theorem SpanBudget.jet (b : SpanBudget C m n) : mixed C [frame 1 1,S] ≤ m := by
  have hl : ProperList [S] := by simpa [ProperList] using S_good
  linarith only [b.jets,jet_index (Z₀:=C) hl b.size.le]
theorem SpanBudget.bound (b : SpanBudget C m n) (p : PolarData Q N D x y a 0) :
    mixed C [varied Ω Q,S] ≤ ((x:ℚ)-y-1)*mixed C [axisU,S] + (y+1)*m := by
  have hs : ProperList [S] := by simpa [ProperList] using S_good
  have hh := p.estimate (Z₀:=C) hs b.size.le
  rw [first_square b.prime b.size b.seed,Nat.cast_zero] at hh
  have hy : (1:ℚ) ≤ y := by exact_mod_cast p.vertical
  linarith only [hh,b.jets,mul_le_mul_of_nonneg_left b.jet (sub_nonneg.mpr hy)]
theorem SpanBudget.price (b : SpanBudget C m n) (p : PolarData Q N D x y a 0) :
    mixed C [varied Ω Q,S] ≤ ((x:ℚ)-y)*n + (y+1)*m := by
  have hxy : (y:ℚ) ≤ x := by exact_mod_cast p.xy
  linarith only [b.bound p,b.lower,mul_le_mul_of_nonneg_left b.value (sub_nonneg.mpr hxy)]
theorem SpanBudget.direct (b : SpanBudget C m n) (p : PolarData Q N D x y a 0)
    (hx : (x:ℚ) ≤ m) (hy : (y:ℚ) ≤ n)
    (hn : Q ∉ C) (hj : J.IsPrime) (hd : dim J = 1) (hl : C ≤ J) (hQ : Q ∈ J) :
    Plane.DirectBox x y (lineN J) m n := by
  have hs : ProperList [S] := by simpa [ProperList] using S_good
  exact ⟨by exact_mod_cast p.vertical,by exact_mod_cast p.xy,hx,hy,b.order,
    (component_cut b.prime b.size hn hj hd hl hQ hs rfl (varied_good _) (varied_var _)).trans (b.price p)⟩
theorem SpanBudget.low (b : SpanBudget C m n) (p : PolarData Q N D x 1 a 0)
    (hx : x ≤ 6) (hg : Plane.fee θ m n ≤ g) :
    mixed C [varied Ω Q,S] ≤ lowDegree g := by
  have ht := b.bound p
  rw [Nat.cast_one] at ht
  have h₁ := (low_charge ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg)))
  have h₂ : (x:ℚ) ≤ 6 := by exact_mod_cast hx
  have h₃ := mul_le_mul_of_nonneg_right h₂ b.lower
  norm_num [Plane.fee,θ] at hg h₁
  linarith only [ht,h₁,h₂,h₃,hg,b.lower,b.value]
end Iris71.Geo
end
end

/- IrisGeoDrop -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Iris71.Geo.Flow
open Module Finset MvPolynomial Koala73.Geometry _root_.Twice.Atlas71 Atlas71.Multi
open scoped Classical
variable {K ι σ : Type} [Field K] [Fintype ι] [Fintype σ]
local notation "A" => MvPolynomial ι K
local notation "B" => MvPolynomial σ K
variable {J : Ideal (MvPolynomial σ K)}
theorem projection_drop [Infinite K] (hj : J.IsPrime) (π : A →ₐ[K] B)
    (l : List (Submodule K A)) (hl : ProperList l) (hd : dim J ≤ l.length)
    (hq : dim (J.comap π) < l.length) : mixed J (l.map (carry π)) = 0 := by
  let I := J.comap π
  let : I.IsPrime := hj.comap π
  let L := FractionRing (B ⧸ J)
  let E := FractionRing (A ⧸ I)
  let ψ := (geomPoint J).comp π
  have he : RingHom.ker ψ = I := congrArg (fun Q : Ideal B => Q.comap π) (ker_geomPoint J)
  let g := Ideal.Quotient.liftₐ I ψ (fun x hx => show x ∈ RingHom.ker ψ by rw [he];exact hx)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← he];exact hx)
  let u : E →ₐ[K] L := IsFractionRing.liftAlgHom hg
  let : Algebra E L := u.toRingHom.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  have h : (geomPoint J).comp π = castTo (geomPoint I) L := by
    apply AlgHom.ext
    intro x
    change ψ x = u (algebraMap (A ⧸ I) E (Ideal.Quotient.mk I x))
    rw [show u = IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    rfl
  obtain ⟨k,hk⟩ := horizontal (geom_ratios I) h hl
    (by rw [ker_geomPoint];exact hd) (by rw [ker_geomPoint];exact hq.le)
  have hh := hk k le_rfl
  rw [ker_geomPoint,ker_geomPoint,mixed_drop hl hq,mul_zero] at hh
  exact hh
theorem square_null {J : Ideal (MvPolynomial σ K)} [Infinite K] (hj : J.IsPrime)
    (hd : dim J ≤ 2) (Q : MvPolynomial σ K) : mixed J [varied K Q,varied K Q] = 0 := by
  let π : MvPolynomial (Fin 1) K →ₐ[K] B := aeval (fun _ => Q)
  let V : Submodule K (MvPolynomial (Fin 1) K) := varied K (MvPolynomial.X 0)
  have hV : Good V := varied_good _
  have hv : carry π V = varied K Q := by
    unfold carry V varied
    rw [Submodule.map_span]
    simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
    rw [show π (MvPolynomial.X 0) = Q from aeval_X ..]
  have ht : dim (J.comap π) ≤ 1 := by
    apply (dim_anti (bot_le : ⊥ ≤ J.comap π)).trans
    rw [dim_zero_ideal,Fintype.card_fin]
  have he := projection_drop hj π [V,V]
    ((show ProperList [V] by simpa [ProperList] using hV).cons hV) hd (by simp;omega)
  simpa only [List.map_cons,List.map_nil,hv] using he
end Iris71.Geo.Flow
end
end

/- IrisGeoValueLaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {J : Ideal R} {F Q : R} {H : Raw} {x a : ℕ}
theorem Branch.value_degree (q : Branch J F) (hy : planeY F = 0) :
    planeX F = degreeOf 0 F := by
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    change m 0 + m 1 + m 2 ≤ degreeOf 0 F
    rw [Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hy.le m hm),
      Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp q.free.le m hm),add_zero,add_zero]
    exact degreeOf_le_iff.mp le_rfl m hm
  apply degreeOf_le_iff.mpr
  intro m hm
  exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (show m 0+m 1+m 2 ≤ planeX F from Finset.le_sup (f:=jetF slots) hm)
theorem Branch.value_pos (q : Branch J F) (hp : J.IsPrime) (hs : Nonconstant J 3)
    (hy : planeY F = 0) : 0 < degreeOf 0 F := by
  obtain ⟨P,hP,hv,hx,_⟩ := q.over hp hs
  have he := Polynomial.eq_C_of_natDegree_eq_zero (hv.trans hy)
  have hn : P.coeff 0 ≠ 0 := fun h => hP.ne_zero (he.trans (by rw [h,map_zero]))
  have ht := Plane.coeff_total_le hx.le hn
  have hh : (P.coeff 0).natDegree ≠ 0 := by
    intro h₀
    have hu := Polynomial.eq_C_of_natDegree_eq_zero h₀
    have hz : (P.coeff 0).coeff 0 ≠ 0 := fun h => hn (hu.trans (by rw [h,map_zero]))
    apply hP.not_isUnit
    rw [he,hu]
    exact ((isUnit_iff_ne_zero.mpr hz).map Polynomial.C).map Polynomial.C
  rw [← q.value_degree hy]
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hh) (by simpa using ht)
theorem Fits.value_derivative (h : Fits H x 0 a 0) :
    pderiv 1 (includeRaw (Flow.drift H)) = pderiv 0 (includeRaw H) := by
  have hv : degreeOf 1 H = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm => (h _ hm).2.1)
  have hv' : degreeOf 1 (pderivX H) = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm => (h _ (support_pderivX_subset H hm)).2.1)
  have hh : degreeOf 1 (pderiv 0 H) = 0 :=
    Nat.eq_zero_of_le_zero ((deriv_degree _ _ _).trans hv.le)
  have ht {P : Raw} (ha : degreeOf 1 P = 0) : pderiv 1 P = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm ha)
  rw [includeRaw,pderiv_map,Flow.drift,map_add,ht hv',pderiv_mul,ht hh,pderiv_X,pderiv_map]
  simp
theorem Fits.cut_shape (h : Fits H x 0 a 0) (hx : 0 < x) :
    Fits H x 1 a 0 ∧ Fits (Flow.drift H) x 1 a 0 := by
  rw [← show min x (0+1) = 1 from min_eq_right hx]
  exact ⟨h.widen,h.drift⟩
theorem Lift.no_value (l : Lift F H) (q : Branch J F)
    (h : Fits H (planeX F) 0 a 0) (hy : planeY F = 0)
    (hx : 0 < degreeOf 0 F) (hp : planeX F < p7000) (hd : F ∣ includeRaw H) :
    includeRaw (Flow.drift H) ∉ J := by
  have hx' : 0 < planeX F := by rwa [q.value_degree hy]
  have hb := (h.cut_shape hx').2
  have ht : degreeOf 4 (Flow.drift H) = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm => (hb _ hm).2.2.2.2)
  intro hm
  have hh := (q.test _ ((raw_var 2 _).trans hb.free) ((raw_var 4 _).trans ht)).mp hm
  have hv : F ∣ pderiv 0 (includeRaw H) := by
    rw [← h.value_derivative]
    obtain ⟨r,hr⟩ := hh
    have he : pderiv 1 F = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hx => mem_vars_iff_degreeOf_ne_zero.mp hx hy)
    rw [hr,pderiv_mul,he,zero_mul,zero_add]
    exact dvd_mul_right ..
  obtain ⟨c,hc,he⟩ := l.proportional hd
  have h₁ : degreeOf 0 (includeRaw H) = degreeOf 0 F := by
    rw [he,degreeOf_mul_eq (by simpa using hc) q.prime.ne_zero,degreeOf_C,zero_add]
  have h₀ : pderiv 0 (includeRaw H) ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw [h₁]; exact nat_ne hx ((q.value_degree hy).symm.trans_lt hp))
  have hu := (var_dvd 0 hv h₀).trans (degreeOf_pderiv_le_sub_one _ _)
  rw [h₁] at hu
  omega
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectChoice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {J Z₀ : Ideal R} {F Q U N D F' : R} {H : Raw} {x y a n d : ℕ}
structure DirectCut (J : Ideal R) (F Q : R) : Prop where
  proper : Q ∉ J
  zeros : ∀ (G : Decoders) (s z : K), aeval (point G s z) F = 0 → aeval (point G s z) Q = 0
  kind : (planeY F = 0 ∧ 0 < planeX F ∧ Q ∈ slab (planeX F) 1 (planeA F) 0) ∨
    ∃ N D, PolarData Q N D (planeX F) (planeY F) (planeA F) 0
theorem Branch.value_cut (q : Branch J F) (hp : J.IsPrime) (hs : Nonconstant J 3)
    (hy : planeY F = 0) (hx : planeX F < p7000) : ∃ Q, DirectCut J F Q := by
  have hu := q.value_pos hp hs hy
  have h₁ : 0 < planeX F := by rwa [q.value_degree hy]
  obtain ⟨H,l⟩ := choose_lift q.prime.ne_zero
  have hb : Fits H (planeX F) 0 (planeA F) 0 := by
    have hh := l.fits q.free
    rw [hy,planeB,q.omitted] at hh
    exact hh
  by_cases hh : includeRaw H ∈ J
  · have he : degreeOf 4 H = 0 :=
      Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun _ hm => (hb _ hm).2.2.2.2))
    have hd := (q.test _ ((raw_var 2 H).trans hb.free) ((raw_var 4 H).trans he)).mp hh
    refine ⟨_,l.no_value q hb hy hu hx hd,?_,.inl ⟨hy,h₁,(hb.cut_shape h₁).2.occurs⟩⟩
    intro G s z hf
    have hv : pderiv 1 H = 0 := pderiv_eq_zero_of_notMem_vars fun hi =>
      mem_vars_iff_degreeOf_ne_zero.mp hi (Nat.eq_zero_of_le_zero
        (degreeOf_le_iff.mpr fun _ hm => (hb _ hm).2.1))
    have hd' : drift H = move H := by rw [move,slope,hv,mul_zero,mul_zero,add_zero]
    rw [hd',raw_eval,move_eval _ _ _ _ hb.free,l.zeros G s z hf,dX_zero,map_zero]
  exact ⟨_,hh,fun G s z hf => by rw [raw_eval,l.zeros G s z hf,map_zero],
    .inl ⟨hy,h₁,(hb.cut_shape h₁).1.occurs⟩⟩
theorem Branch.choice (b : Branch J F') (hp : J.IsPrime) (hs : Nonconstant J 3)
    (h : v 3 ^ n - v 4 ∈ J) (q : PlaneLaw Z₀ F d) (hl : Z₀ ≤ J)
    (hx : planeX F' < p7000) (hre : planeA F < n)
    (ha : 0 < planeY F → ∃ Q N D, Probe Z₀ F Q N D ∧ Q ∉ J) :
    ∃ U, DirectCut J F' U := by
  by_cases hy : planeY F' = 0
  · exact b.value_cut hp hs hy hx
  have hh : 0 < planeY F :=
    (Nat.pos_of_ne_zero hy).trans_le (b.widths h q hl hre).2
  obtain ⟨Q,N,D,hq,hn⟩ := ha hh
  obtain ⟨U,N',D',hu,hu',he⟩ := b.successor h q hl hq hn (Nat.pos_of_ne_zero hy)
  exact ⟨U,hu,he,.inr ⟨N',D',hu'⟩⟩
theorem put_height (F : R) (n : ℕ) : planeA (put Ω n F) ≤ planeA F+n*planeB F := by
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨a,ha,rfl⟩ := put_support _ _ hm
  have hs : a 3 ≤ planeA F := degreeOf_le_iff.mp le_rfl _ ha
  have ht : a 4 ≤ planeB F := degreeOf_le_iff.mp le_rfl _ ha
  simpa [relocate] using Nat.add_le_add hs (Nat.mul_le_mul_left n ht)
theorem Branch.seed_bound (b : Branch J F') (h : v 3 ^ n - v 4 ∈ J)
    (q : PlaneLaw Z₀ F d) (hl : Z₀ ≤ J) (ha : planeA F < n) :
    planeA F' ≤ planeA F+n*planeB F :=
  (var_dvd 3 (b.specializes h (hl q.mem) q.free) (put_ne q.prime.ne_zero ha)).trans (put_height ..)
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectWidth -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
variable {A B : System} {C : Ideal R} {F Q : R} {a x y : ℚ}
theorem proper1 (ha : Good A) : ProperList [A] := by simpa [ProperList] using ha
theorem swap2 (hd : dim C ≤ 2) (ha : Good A) (hb : Good B) : mixed C [A,B] = mixed C [B,A] :=
  mixed_perm ((proper1 hb).cons ha) hd (List.Perm.swap _ _ _)
theorem positive2 (hd : dim C ≤ 2) (ha : Good A) (hb : Good B) : 0 ≤ mixed C [A,B] :=
  mixed_nonneg ((proper1 hb).cons ha) hd
theorem plane_house (hd : dim C ≤ 2) (ha : Good A) :
    mixed C [axisU,A] ≤ mixed C [frame 1 1,A] :=
  mixed_mono (proper1 ha) hd axisU_good (frame_good ..)
    (axisU_in.trans (frame_order le_rfl (by decide)))
theorem slab_house {x y a b : ℕ} (hd : dim C ≤ 2) (ha : Good A) (hxy : y ≤ x)
    (hq : Q ∈ slab x y a b) :
    mixed C [varied Ω Q,A] ≤
      ((x:ℚ)-y)*mixed C [axisU,A] + y*mixed C [frame 1 1,A] +
        (a*mixed C [S,A] + b*mixed C [T,A]) := by
  have h : varied Ω Q ≤ slab x y a b := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact (slab_good ..).1
    rw [Set.mem_singleton_iff] at hz
    exact hz.symm ▸ hq
  rw [← slab_mixed (proper1 ha) hd hxy]
  exact mixed_mono (proper1 ha) hd (varied_good _) (slab_good ..) h
theorem DirectCut.upper (q : DirectCut C F Q) (hp : C.IsPrime) (hd : dim C ≤ 2)
    (ha : (planeA F : ℚ) ≤ a) (hy : (planeY F : ℚ) ≤ y) :
    mixed C [varied Ω Q,axisU] ≤
      ((y+1)/2)*mixed C [frame 2 2,axisU] + a*mixed C [axisU,S] := by
  have hz : mixed C [axisU,axisU] = 0 := square_null hp hd (MvPolynomial.X 0)
  have hs := mul_le_mul_of_nonneg_right ha (positive2 hd S_good axisU_good)
  have hh := jet_index (Z₀:=C) (proper1 axisU_good) hd
  have hx := mul_le_mul_of_nonneg_right hy (positive2 hd (frame_good 2 2) axisU_good)
  rw [swap2 hd axisU_good S_good]
  rcases q.kind with ⟨hy',hx',hc⟩ | ⟨N,D,hc⟩
  · have he := slab_house hd axisU_good hx' hc
    rw [hz,Nat.cast_one,Nat.cast_zero] at he
    rw [hy',Nat.cast_zero] at hx
    linarith only [hs,hh,hx,he]
  have he := hc.estimate (proper1 axisU_good) hd
  have h₁ : (1:ℚ) ≤ planeY F := by exact_mod_cast hc.vertical
  rw [hz,Nat.cast_zero] at he
  linarith only [hs,hx,he,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₁)]
theorem DirectCut.second (q : DirectCut C F Q) (hd : dim C ≤ 2)
    (ha : (planeA F : ℚ) ≤ a) (hx : (planeX F : ℚ) ≤ x) :
    mixed C [varied Ω Q,frame 1 1] ≤ mixed C [frame 2 2,frame 1 1] +
      (x-1)*mixed C [frame 1 1,frame 1 1] + a*mixed C [frame 1 1,S] := by
  have hs := mul_le_mul_of_nonneg_right ha (positive2 hd S_good (frame_good 1 1))
  have hh := jet_index (Z₀:=C) (proper1 (frame_good 1 1)) hd
  have hz := positive2 hd axisU_good (frame_good 1 1)
  have hv := plane_house hd (frame_good 1 1)
  have hx' := mul_le_mul_of_nonneg_right hx (hz.trans hv)
  rw [swap2 hd (frame_good ..) S_good]
  rcases q.kind with ⟨_,hu,hc⟩ | ⟨N,D,hc⟩
  · have he := slab_house hd (frame_good 1 1) hu hc
    rw [Nat.cast_one,Nat.cast_zero] at he
    have h₁ : (1:ℚ) ≤ planeX F := by exact_mod_cast hu
    linarith only [he,hs,hh,hx',hz,hv,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₁)]
  have he := hc.estimate (proper1 (frame_good 1 1)) hd
  have h₁ : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast hc.xy
  rw [Nat.cast_zero] at he
  linarith only [he,hs,hx',hz,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₁)]
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectScalar -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule MvPolynomial _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable {J C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {x m n g η D : ℚ}
theorem Branch.scalar_poly {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
    [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E} (q : Branch C F)
    (hp : C.IsPrime) (hs : Nonconstant C 3) (hy : planeY F = 0) (hl : C ≤ J) (hf : Fibre J f) :
    (minpoly (Generic 1) (f (v 0))).natDegree ≤ planeX F := by
  obtain ⟨A,hA,hv,hu,ha⟩ := q.over hp hs
  have he : ((fibrePoint f).comp (toFour)).comp (insertUV (Generic 1)) =
      Polynomial.aevalAeval (f (v 0)) (f (v 1)) := by
    apply (Polynomial.aevalAevalEquiv (Generic 1) E).symm.injective
    simp only [Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,insertUV,
      Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,rename_X,fibrePoint,aeval_X]
    rfl
  have hv₀ : Polynomial.aevalAeval (f (v 0)) (f (v 1)) A = 0 := by
    rw [← he,AlgHom.comp_apply,AlgHom.comp_apply,ha,hf.read,← hf.vanish]
    exact hl q.mem
  have hz := Polynomial.eq_C_of_natDegree_eq_zero (hv.trans hy)
  have hn : A.coeff 0 ≠ 0 := fun h₀ => hA.ne_zero (hz.trans (by rw [h₀,map_zero]))
  rw [hz,Polynomial.aevalAeval_C] at hv₀
  have ht := Plane.coeff_total_le hu.le hn
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hv₀) hn).trans (by simpa using ht)
theorem Branch.scalar_bill (q : Branch C F) (hp : C.IsPrime)
    (hs : Nonconstant C 3) (hy : planeY F = 0) (hl : C ≤ J) (hj : J.IsPrime) (hd : dim J = 1)
    (hs' : Nonconstant J 3) (hu : Nonconstant J 0) (hn : lineN J < p7000)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hx : ((9920+h:ℕ):ℚ) * planeX F ≤ x) (hm : (planeX F:ℚ) ≤ D) :
    reciprocal x * Γ.card ≤ D*mixed J [axisU] := by
  apply via_line hj hd hs'
  intro E _ _ _ _ _ f hf
  have hv : 1 ≤ planeX F := by rw [q.value_degree hy];exact q.value_pos hp hs hy
  exact (hf.value_weighted hd.le hu hz pk ht hΓ hn hv hx
    ((q.scalar_poly hp hs hy hl hf).trans (Nat.le_succ _))).trans
    (mul_le_mul_of_nonneg_right hm (mixed_nonneg (proper1 axisU_good) hd.le))
theorem degree_bill (hj : J.IsPrime) (hd : dim J = 1) (hs' : Nonconstant J 3)
    (hu : Nonconstant J 0) (hn : lineN J < p7000) (hz : On G s J Γ)
    (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hD : 2 ≤ D) (hj' : lineN J ≤ D) :
    reciprocal (P.L₀ * D) * Γ.card ≤ (D-1)*mixed J [axisU] := by
  apply via_line hj hd hs'
  intro E _ _ _ _ _ f hf
  have h₁ : 1 ≤ ⌊D-1⌋₊ := Nat.le_floor (by push_cast;linarith only [hD])
  have h₂ := Nat.floor_le (by linarith only [hD] : 0 ≤ D-1)
  have hx : ((9920+h:ℕ):ℚ)*⌊D-1⌋₊ ≤ P.L₀*D :=
    mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only [h₂]) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hf.degree] at hj'
  have h₃ : finrank (Generic 1) E ≤ ⌊D-1⌋₊+1 := by
    apply Nat.sub_le_iff_le_add.mp
    apply Nat.le_floor
    rw [Nat.cast_sub (Module.finrank_pos (R:=Generic 1) (M:=E)),Nat.cast_one]
    linarith only [hj']
  exact (hf.value_weighted hd.le hu hz pk ht hΓ hn h₁ hx ((minpoly.natDegree_le _).trans h₃)).trans
    (mul_le_mul_of_nonneg_right h₂ (mixed_nonneg (proper1 axisU_good) hd.le))
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectSpan -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule MvPolynomial _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {x y m n g η D : ℚ}
structure LawBudget (C : Ideal R) (F Q : R) (m n : ℚ) : Prop extends SpanBudget C m n where
  branch : Branch C F
  cut : DirectCut C F Q
  width : (planeX F:ℚ) ≤ m
  height : (planeY F:ℚ) ≤ n
  limit : m ≤ 20000
theorem DirectCut.seed (q : DirectCut C F Q) (hp : C.IsPrime) (hd : dim C = 2)
    (hs : Nonconstant C 3) (hx : (planeX F:ℚ) ≤ x) (hy : (planeY F:ℚ) ≤ y) :
    mixed C [varied Ω Q,S] ≤
      x*mixed C [axisU,S] + ((y+1)/2)*mixed C [frame 2 2,S] := by
  have hs' := positive2 hd.le axisU_good S_good
  have hm := positive2 hd.le (frame_good 2 2) S_good
  have hh := jet_index (Z₀:=C) (proper1 S_good) hd.le
  have hu := mul_le_mul_of_nonneg_right hx hs'
  have hv := mul_le_mul_of_nonneg_right hy hm
  rcases q.kind with ⟨hy',hx',hc⟩ | ⟨N,D,hc⟩
  · have he := slab_house hd.le S_good hx' hc
    rw [first_square hp hd hs,Nat.cast_one,Nat.cast_zero] at he
    rw [hy',Nat.cast_zero] at hv
    linarith only [he,hh,hu,hv,hs']
  have he := hc.estimate (proper1 S_good) hd.le
  have h₁ : (1:ℚ) ≤ planeY F := by exact_mod_cast hc.vertical
  rw [first_square hp hd hs,Nat.cast_zero] at he
  linarith only [he,hu,hv,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₁),
    mul_nonneg (show 0 ≤ (planeY F:ℚ)+1 by positivity) hs']
theorem LawBudget.at_most (b : LawBudget C F Q m n) :
    mixed C [varied Ω Q,S] ≤ m*(2*m+1) := by
  have hp := (Nat.cast_nonneg _).trans b.width
  have hh := b.cut.seed b.prime b.size b.seed b.width (b.height.trans b.order)
  linarith only [hh,mul_le_mul_of_nonneg_left (b.value.trans b.order) hp,
    mul_le_mul_of_nonneg_left b.jets (show 0 ≤ m+1 by linarith only [hp])]
theorem LawBudget.small (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) : lineN J < p7000 := by
  have hh := component_cut b.prime b.size b.cut.proper hj hd hl hq (proper1 S_good) rfl
    (varied_good _) (varied_var _)
  refine (hh.trans b.at_most).trans_lt ?_
  have hm := b.limit
  have hp := (Nat.cast_nonneg _).trans b.width
  have hz : (20000:ℚ)*(2*20000+1) < p7000 := by norm_num [p7000]
  exact lt_of_le_of_lt (mul_le_mul hm (by linarith only [hm])
    (by linarith only [hp]) (by norm_num)) hz
theorem LawBudget.min (b : LawBudget C F Q m n) : 1 ≤ m := by
  apply le_trans _ b.width
  rcases b.cut.kind with ⟨_,hx,_⟩ | ⟨_,_,h⟩
  · exact_mod_cast hx
  exact_mod_cast h.vertical.trans_le h.xy
theorem LawBudget.low_bill (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hg : Plane.fee θ m n ≤ g) (hx : planeX F ≤ 6) (hy : planeY F ≤ 1) :
    reciprocal (P.L₀ * lowDegree g) * Γ.card ≤ (lowDegree g-1)*mixed J [axisU] := by
  have hD : 10 ≤ lowDegree g := le_max_left _ _
  have hn := b.small hj hd hl hq
  rcases b.cut.kind with ⟨hy',_,_⟩ | ⟨N,D,hc⟩
  · have hx' : (planeX F:ℚ) ≤ 6 := by exact_mod_cast hx
    exact b.branch.scalar_bill b.prime b.seed hy' hl hj hd hs hu hn hz pk ht hΓ
      (mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only [hx',hD])
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only [hx',hD])
  have h₁ : planeY F = 1 := le_antisymm hy hc.vertical
  rw [h₁] at hc
  exact degree_bill hj hd hs hu hn hz pk ht hΓ (by linarith only [hD])
    ((component_cut b.prime b.size b.cut.proper hj hd hl hq (proper1 S_good) rfl
      (varied_good _) (varied_var _)).trans (b.low hc hx hg))
end Iris71.Geo.Flow
end
end
end Twice
