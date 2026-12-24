-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart095
import Mathlib.Algebra.Polynomial.Roots

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
variable {r H e g : ℕ} {P : Polynomial (Polynomial (Polynomial F))} {R S : Polynomial (Polynomial F)}
def specialize (P : Aj) (z : F) : Bi :=
  P.map (mapRingHom (evalRingHom z))
theorem picked_dvd (P : Aj) (z c : F) :
    (specialize P z).content ∣ (P.eval (C (C c))).map (evalRingHom z) := by
  let φ := mapRingHom (evalRingHom z)
  have ht : C (specialize P z).content ∣ specialize P z :=
    (dvd_content_iff_C_dvd).mp dvd_rfl
  have hm := map_dvd (evalRingHom (φ (C (C c)))) ht
  change eval (φ (C (C c))) (C _) ∣ eval (φ (C (C c))) (P.map φ) at hm
  rw [eval_C,eval_map,eval₂_at_apply] at hm
  exact hm
theorem pick_max (hp : P ≠ 0) :
    ∃ j, P.coeff j ≠ 0 ∧ ∀ i, (P.coeff i).natDegree ≤ (P.coeff j).natDegree := by
  obtain ⟨j,hj,h⟩ := exists_max_image P.support (fun i => (P.coeff i).natDegree)
    (support_nonempty.mpr hp)
  refine ⟨j,Polynomial.mem_support_iff.mp hj,fun i => ?_⟩
  by_cases hn : P.coeff i = 0
  · rw [hn,natDegree_zero]; exact Nat.zero_le _
  exact h i (Polynomial.mem_support_iff.mpr hn)
theorem pick_good [Fintype F] {j : ℕ} (hp : P.IsPrimitive) (hr : P.coeff j ≠ 0)
    (hc : (P.coeff j).natDegree * P.natDegree < Fintype.card F) :
    ∃ c : F, IsCoprime ((P.coeff j).map η) ((P.eval (C (C c))).map η) := by
  let L := FractionRing F[X]
  let ι := (η).comp (C : F →+* F[X])
  have hi := IsFractionRing.injective F[X] L
  have hn : (P.coeff j).map η ≠ 0 :=
    fun h => hr (Polynomial.map_injective η hi (h.trans (Polynomial.map_zero η).symm))
  have ht := Nat.mul_le_mul (natDegree_map_le (p:=P.coeff j) (f:=η))
    (natDegree_map_le (p:=P) (f:=π₁))
  obtain ⟨c,hc⟩ := avoid_roots ι (P.map π₁) ((P.coeff j).map η)
    (primitive_over (L:=L) hp) hn (ht.trans_lt hc)
  have he : (P.eval (C (C c))).map η = eval (C (ι c)) (P.map π₁) := by
    rw [eval_map]
    have hι : C (ι c) = π₁ (C (C c)) := by
      change C (η (C c)) = (C (C c)).map η
      rw [Polynomial.map_C]
    rw [hι,eval₂_at_apply]
    rfl
  exact ⟨c,by rw [he]; exact hc⟩
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B : Type*} [CommRing A] [CommRing B] {c : A}
    {E d m : ℕ} {f g : A[X]} {q r : Polynomial (Polynomial A)}
theorem Fit.eval_le (h : Fit q E d) (hf : f.natDegree ≤ d) : (q.eval f).natDegree ≤ E := by
  rw [eval_eq_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact natDegree_mul_le.trans
    ((Nat.add_le_add_left (natDegree_pow_le.trans (Nat.mul_le_mul_left i hf)) _).trans
      (h i (Polynomial.mem_support_iff.mp hi)))
theorem Fit.eval_shift (h : Fit q E d) (hf : f.natDegree ≤ d) :
    (shift E d c q).eval (warp d c f) = warp E c (q.eval f) := by
  rw [eval_eq_sum,eval_eq_sum,Polynomial.sum,Polynomial.sum,shift_support,warp_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have ht := h i (Polynomial.mem_support_iff.mp hi)
  have hm := warp_mul (c:=c) (h.slice i)
    (natDegree_pow_le (n:=i) (p:=f) |>.trans (Nat.mul_le_mul_left i hf))
  rw [Nat.sub_add_cancel (show i*d ≤ E by omega),warp_pow hf] at hm
  rw [coeff_shift]
  exact hm.symm
theorem Fit.one (h : Fit q E d) :
    (shift E d c q).map (evalRingHom 1) = q.map (evalRingHom (1+c)) := by
  ext i : 2
  rw [coeff_map,coeff_map,coeff_shift,coe_evalRingHom,coe_evalRingHom]
  exact warp_one (h.slice i)
theorem Fit.eval_dy (h : Fit q E d) (hf : f.natDegree ≤ d) :
    (derivative (shift E d c q)).eval (warp d c f) =
      warp (E-d) c ((derivative q).eval f) := by
  rw [shift_dy,h.dy.eval_shift hf]
theorem Fit.top_deg (h : Fit q E d) (hf : f.natDegree ≤ d)
    (hc : ((derivative q).eval f).eval c ≠ 0) :
    E ≤ ((derivative (shift E d c q)).eval (warp d c f)).natDegree + d := by
  rw [h.eval_dy hf]
  apply Nat.sub_le_iff_le_add.mp
  apply le_natDegree_of_ne_zero
  rwa [warp_lead]
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B : Type*} [CommRing A] [CommRing B] {c : A}
    {E d m : ℕ} {f g : A[X]} {q r : Polynomial (Polynomial A)}
theorem Size.zero_pow (v : Size A) {x : A} (hx : v.ok x 0) (n : ℕ) :
    v.ok (x^n) 0 := by
  induction n with
  | zero => rw [pow_zero]; exact v.one
  | succ n ih => rw [pow_succ]; exact v.mul ih hx
theorem Size.warp_ok (v : Size A) (hc : v.ok c 0) (hf : v.lift.ok f m) :
    v.lift.ok (warp E c f) m := by
  have h : v.lift.ok (taylor c f) m := by
    rw [taylor_apply,comp_eq_sum_left,Polynomial.sum]
    apply v.lift.sum_ok
    intro i _
    exact v.lift.mul (v.c_ok (hf i)) (v.lift.zero_pow (v.lift.add (v.x_ok 0) (v.c_ok hc)) i)
  intro i
  rw [warp,coeff_reflect]
  apply h
theorem Size.shift_ok (v : Size A) (hc : v.ok c 0) (hq : v.lift.lift.ok q m) :
    v.lift.lift.ok (shift E d c q) m := by
  intro i
  rw [coeff_shift]
  exact v.warp_ok hc (hq i)
theorem flat_point {D : Derivation ℤ A A} {x : A} (hx : D x = 0)
    (f : A[X]) : D (evalRingHom x f) = evalRingHom x (byCoeff D f) := by
  have hv := rule (e:=D) (d:=D) (fun a => (rfl : D (algebraMap A A a) = _)) f x
  rw [hx,mul_zero,add_zero,Algebra.algebraMap_self,Polynomial.map_id,Polynomial.map_id] at hv
  exact hv
theorem shift_diff (h : Fit q E d) {D : Derivation ℤ A A} (hc : D c = 0) :
    (byCoeff (byCoeff D) (shift E d c q)).map (evalRingHom 1) =
      (byCoeff (byCoeff D) q).map (evalRingHom (1+c)) := by
  have hv : D (1+c) = 0 := by rw [map_add,D.map_one_eq_zero,hc,add_zero]
  rw [← byCoeff_commute (flat_point D.map_one_eq_zero),h.one,
    byCoeff_commute (flat_point hv)]
theorem shift_check (h : Fit q E d) {D : Derivation ℤ A A} (hc : D c = 0) :
    (resultant (shift E d c q) (byCoeff (byCoeff D) (shift E d c q)) m m).eval 1 =
      (resultant q (byCoeff (byCoeff D) q) m m).eval (1+c) := by
  rw [← coe_evalRingHom,← coe_evalRingHom,← resultant_map_map,← resultant_map_map,
    shift_diff h hc,h.one]
theorem shift_sep (h : Fit q E d) :
    (resultant (shift E d c q) (derivative (shift E d c q)) m m).eval 1 =
      (resultant q (derivative q) m m).eval (1+c) := by
  rw [← coe_evalRingHom,← coe_evalRingHom,← resultant_map_map,← resultant_map_map,
    ← derivative_map,← derivative_map,h.one]
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] [Fintype F] {S s : Finset F} {E e : ℕ}
theorem choose_point (T : Polynomial (Polynomial F)) (Q : F → F[X])
    (ht : T ≠ 0) (hT : T.natDegree ≤ e) (hq : ∀ z ∈ s, (Q z).natDegree ≤ E)
    (hcard : S.card + e + s.card*E < Fintype.card F) :
    ∃ c : F, c ∉ S ∧ T.eval (1+C c) ≠ 0 ∧ ∀ z ∈ s, Q z ≠ 0 → (Q z).eval c ≠ 0 := by
  let U := univ.filter fun c : F => T.eval (1+C c) = 0
  have hU : U.card ≤ e := by
    have h : U.card ≤ T.roots.toFinset.card := by
      apply card_le_card_of_injOn (fun c => 1+C c)
      · intro c hc
        exact Multiset.mem_toFinset.mpr ((mem_roots ht).mpr (mem_filter.mp hc).2)
      intro x _ y _ he
      exact C_injective (add_left_cancel he)
    exact h.trans ((Multiset.toFinset_card_le _).trans ((card_roots' T).trans hT))
  let V := s.biUnion fun z => (Q z).roots.toFinset
  have hV : V.card ≤ s.card*E := by
    apply card_biUnion_le.trans
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun z hz => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hq z hz))
  have hW : (S ∪ U ∪ V).card < (univ : Finset F).card := by
    rw [card_univ]
    exact (card_union_le ..).trans_lt
      ((Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left hU _)) hV).trans_lt hcard)
  obtain ⟨c,_,hc⟩ := Finset.not_subset.mp (mt card_le_card (not_le_of_gt hW))
  rw [mem_union,mem_union,not_or,not_or] at hc
  exact ⟨c,hc.1.1,fun he => hc.1.2 (mem_filter.mpr ⟨mem_univ _,he⟩),fun z hz hn he =>
    hc.2 (mem_biUnion.mpr ⟨z,hz,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr he)⟩)⟩
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
variable {T : Finset ι} {v c : ι → k}
variable {a : σ → k} {p : ι → MvPolynomial σ k}
variable {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k} {w : σ → ℕ}
theorem defect {M : Matrix (Fin e) (Fin e) (MvPolynomial σ k)} (U V : Fin d → Fin e → k)
    (h : ∀ i j, eval a (M i j) = ∑ l, U l i * V l j) (he : d+m ≤ e) :
    M.det ∈ thick a m := by
  let Y : Fin d ⊕ Fin e → Fin e → MvPolynomial σ k := Sum.elim (fun l i ↦ C (U l i))
    (fun l i ↦ M i l - C (eval a (M i l)))
  let Z : Fin d ⊕ Fin e → Fin e → MvPolynomial σ k := Sum.elim (fun l j ↦ C (V l j))
    (fun l j ↦ if l=j then 1 else 0)
  have hh : M = Matrix.of fun i j ↦ ∑ l, Y l i * Z l j := by
    ext i j : 1
    simp only [of_apply,Fintype.sum_sum_type,Y,Z,Sum.elim_inl,Sum.elim_inr,
      ←map_mul,←map_sum,←h,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    ring
  rw [hh,decompose univ Y Z]
  refine Ideal.sum_mem _ fun f _ ↦ ?_
  apply Ideal.mul_mem_right
  by_cases hf : Function.Injective f
  · rw [det_apply']
    refine Ideal.sum_mem _ fun π _ ↦ Ideal.mul_mem_left _ _ ?_
    apply high_product
    have ha : (univ.filter (fun j ↦ ¬eval a (Y (f j) (π j)) = 0)).card ≤ d := by
      let W := (univ : Finset (Fin d)).image (Sum.inl : Fin d → Fin d ⊕ Fin e)
      have hc : W.card ≤ d := card_image_le.trans (by simp)
      refine le_trans (card_le_card_of_injOn f ?_ hf.injOn) hc
      intro j hj
      have hn := (mem_filter.mp hj).2
      cases ht : f j with
      | inl x => exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
      | inr x => simp [Y,ht] at hn
    simp only [of_apply]
    have ht := card_filter_add_card_filter_not (s:=univ) (fun j ↦ eval a (Y (f j) (π j)) = 0)
    rw [card_univ,Fintype.card_fin] at ht
    omega
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i,j,hij,hne⟩ := hf
  rw [det_zero_of_column_eq hne (by intro l; simp only [of_apply,hij])]
  exact Ideal.zero_mem _
end Koala73.Window
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {T S : Finset (σ → k)} {P : Ideal (MvPolynomial σ k)} {b : ℚ}
  {t : (σ → k) → ℕ} {g : MvPolynomial σ k} {L : ℕ}
theorem Cap.shift {F : ℕ → ℕ} {d : ℕ} {c : ℚ} (h : Cap F d c) (l : ℕ) :
    Cap (fun n => F (n + l)) d c := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Polynomial.taylor (l : ℚ) Q,by rwa [Polynomial.natDegree_taylor],
    by rwa [Polynomial.coeff_taylor_of_natDegree_le _ hq],?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [Polynomial.taylor_eval,← Nat.cast_add]
  exact hn _ (by omega)
theorem local_mono (P : Ideal R) (x : σ → k) {a b : ℕ} (h : a ≤ b) :
    localSize P x a ≤ localSize P x b := by
  have hi : P ⊔ thick x (b+1) ≤ P ⊔ thick x (a+1) :=
    sup_le_sup_left (thick_anti x (by omega)) _
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := (Ideal.Quotient.factorₐ k hi).toLinearMap) (Ideal.Quotient.factor_surjective hi)
def spread (P : Ideal R) (S : Finset (σ → k)) (t : (σ → k) → ℕ) (n : ℕ) :=
  ∑ x ∈ S, ∑ j ∈ range (t x), localSize P x (n+j)
theorem spread_ge (n : ℕ) : (∑ x ∈ S, localSize P x n * t x) ≤ spread P S t n := by
  apply sum_le_sum
  intro x _
  have he := sum_le_sum (s := range (t x)) (f := fun _ => localSize P x n)
    (g := fun j => localSize P x (n+j)) (fun j _ => local_mono P x (by omega))
  simpa only [sum_const,card_range,smul_eq_mul,mul_comm] using he
theorem spread_step (hv : ∀ x ∈ S, g ∈ thick x (t x)) (ht : ∀ x ∈ S, t x ≤ L)
    (n : ℕ) : spread P S t (n+1) ≤ volume (P ⊔ Ideal.span {g}) S (n+1+L) + spread P S t n := by
  rw [volume,spread,spread,←sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have he := sum_range_succ' (fun j => localSize P x (n+j)) (t x)
  rw [sum_range_succ] at he
  have heq : (fun j => localSize P x (n+(j+1))) = (fun j => localSize P x (n+1+j)) := by
    funext j
    rw [show n + (j+1) = n+1+j by omega]
  rw [heq] at he
  simp only [Nat.add_zero] at he
  have hi := local_step P P g x n (t x) Ideal.le_colon (hv x hx)
  have hl := local_mono (P ⊔ Ideal.span {g}) x
    (show n+t x ≤ n+1+L by have := ht x hx; omega)
  refine Nat.add_le_add_iff_right.mp (show _ + localSize P x n ≤ _ from ?_)
  rw [← he]
  omega
end Koala73.Geometry
end
end
