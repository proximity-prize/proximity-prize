import ProximityPrize.SubmissionLower.Upper7101
set_option linter.all false

/- Adapted from eylonyogev’s 71.00 proof for the 178373 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
theorem primitive (U W : Polynomial K) (hn : U ≠ 0) :
    ∃ R A D : Polynomial K, IsCoprime A D ∧ U = R*A ∧ W = R*D ∧
    R.natDegree + P0.amplitudeDegree A D = P0.amplitudeDegree U W := by
  obtain ⟨A,ha⟩ := gcd_dvd_left U W
  obtain ⟨D,hd⟩ := gcd_dvd_right U W
  have hr : gcd U W ≠ 0 := left_ne_zero_of_mul (ha ▸ hn : gcd U W * A ≠ 0)
  have hA : A ≠ 0 := right_ne_zero_of_mul (ha ▸ hn : gcd U W * A ≠ 0)
  obtain ⟨x,y,h⟩ := exists_gcd_eq_mul_add_mul U W
  refine ⟨gcd U W,A,D,⟨x,y,?_⟩,ha,hd,?_⟩
  · apply mul_left_cancel₀ hr
    calc
      _ = (gcd U W * A)*x + (gcd U W * D)*y := by ring
      _ = gcd U W * 1 := by rw [←ha,←hd,←h,mul_one]
  unfold P0.amplitudeDegree
  have he : U.natDegree = (gcd U W).natDegree + A.natDegree :=
    (congrArg natDegree ha).trans (natDegree_mul hr hA)
  by_cases hD : D = 0
  · have hW : W = 0 := hd.trans (by rw [hD,mul_zero])
    rw [he,hD,natDegree_zero,max_eq_left (Nat.zero_le _)]
    exact (max_eq_left (by rw [hW,natDegree_zero]; omega)).symm
  have he' : W.natDegree = (gcd U W).natDegree + D.natDegree :=
    (congrArg natDegree hd).trans (natDegree_mul hr hD)
  omega
variable (h : Chord r g t B V F a w)
include h
theorem amplitude :
    ∃ R A D : Polynomial K, IsCoprime A D ∧ F w = R*A ∧ F 1 - F 0 = R*D ∧
      R.natDegree + P0.amplitudeDegree A D = a := by
  have hn : F w ≠ 0 := fun he => h.safe _ h.anchor 0 (by rw [he,eval_zero])
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ t, z ≠ w := by
    by_contra! hh
    have ht := Finset.card_le_one.mpr (show ∀ x ∈ t, ∀ y ∈ t, x = y from
      fun x hx y hy => (hh _ hx).trans (hh _ hy).symm)
    have := h.large
    omega
  have he : C (z-w) * (F 1 - F 0) = F z - F w := by
    rw [h.affine z,h.affine w,map_sub]
    ring
  have hw := natDegree_sub_le (F z) (F w)
  rw [←he,natDegree_C_mul (sub_ne_zero.mpr hz'),h.height _ hz,h.height _ h.anchor,max_self] at hw
  have hq : P0.amplitudeDegree (F w) (F 1 - F 0) = a := by
    rw [P0.amplitudeDegree,h.height _ h.anchor,max_eq_left hw]
  rw [←hq]
  exact primitive _ _ hn
end Koala73.Slices.Orbit.Paired7101
end
end

/- DualModel71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
structure Realizes (r : I → K) (B V : Polynomial K) (F : Decoders) (a : ℕ) (w : K)
    {u : Words} (M : P1.ModelAt 11304 u ∅) : Prop where
  start : M.shift = w
  plane₀ : M.pencil₀ = 0
  plane₁ : M.pencil₁ = 0
  word : M.word = r
  norm : M.E = normalize B
  residue : M.Q + M.E * (V / M.E) = V
  amplitude : ∀ z, M.factor * M.amplitude z = F z
  fee : M.factor.natDegree + P0.amplitudeDegree M.A₀ M.A₁ = a
theorem model (h : Chord r g t B V F a w) (hb : B.natDegree+a ≤ 11304) :
    ∃ (u : Words) (M : P1.ModelAt 11304 u ∅), Realizes r B V F a w M := by
  obtain ⟨R,A,D,hcop,hA,hD,hfee⟩ := amplitude h
  let E := normalize B
  let Q := V % E
  have hn : E.Monic := monic_normalize h.nonzero
  have hd : E ∣ B := normalize_dvd_iff.mpr (dvd_refl B)
  have he : NoSites E := fun i hi => h.sites i (eval_eq_zero_of_dvd_of_eval_eq_zero hd hi)
  have hR : R ∣ F w := ⟨A,hA⟩
  have hr : NoSites R := fun i hi => h.safe _ h.anchor i (eval_eq_zero_of_dvd_of_eval_eq_zero hR hi)
  have hf := (h.clean w h.anchor).of_isCoprime_of_dvd_left hd
  have hq : IsCoprime Q E := by
    have hv := h.slope.symm.of_isCoprime_of_dvd_right hd
    rw [← EuclideanDomain.mod_add_div V E] at hv
    exact hv.of_add_mul_left_left
  let u₁ (i : I) := (Q.eval (P1.node i) + R.eval (P1.node i) * D.eval (P1.node i) * r i) /
    E.eval (P1.node i)
  let u₀ (i : I) := (R.eval (P1.node i) * A.eval (P1.node i) * r i) / E.eval (P1.node i) - w * u₁ i
  let u : Words := ![u₀,u₁]
  have h₀ : ∀ i, E.eval (P1.node i) * (u 0 i + w * u 1 i - (0 : Polynomial K).eval (P1.node i)) =
      R.eval (P1.node i) * A.eval (P1.node i) * r i := by
    intro i
    change _ * (u₀ i + w*u₁ i - _) = _
    rw [eval_zero,sub_zero]
    unfold u₀
    rw [sub_add_cancel,mul_div_cancel₀ _ (he i)]
  have h₁ : ∀ i, E.eval (P1.node i) * (u 1 i - (0 : Polynomial K).eval (P1.node i)) =
      Q.eval (P1.node i) + R.eval (P1.node i) * D.eval (P1.node i) * r i := by
    intro i
    change _ * (u₁ i - _) = _
    rw [eval_zero,sub_zero]
    exact mul_div_cancel₀ _ (he i)
  have hE : E.natDegree = B.natDegree := natDegree_normalize
  let M : P1.ModelAt 11304 u ∅ := {
    shift := w, pencil₀ := 0, pencil₁ := 0
    pencil₀_degree := by rw [degree_zero]; exact WithBot.bot_lt_coe _
    pencil₁_degree := by rw [degree_zero]; exact WithBot.bot_lt_coe _
    E := E, factor := R, Q := Q, A₀ := A, A₁ := D, word := r
    word_fixed := h.prime
    word_deleted := fun i hi => (Finset.notMem_empty i hi).elim
    E_monic := hn, E_nodes := he, factor_nodes := fun i _ => hr i
    coprime_factor := hf.of_isCoprime_of_dvd_right hR
    offset_proper := degree_mod_lt _ hn.ne_zero, offset_reduced := hq
    adjacent_coprime := (h.sep.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (_root_.map_dvd turn hd)
    amplitudes_primitive := hcop
    first_amplitude_unit := hf.symm.of_isCoprime_of_dvd_left ⟨R,hA.trans (mul_comm ..)⟩
    height_bound := by omega
    first_word := fun i _ => h₀ i, second_word := fun i _ => h₁ i }
  refine ⟨u,M,rfl,rfl,rfl,rfl,rfl,EuclideanDomain.mod_add_div _ _,?_,hfee⟩
  intro z
  change R * (A + C (z-w) * D) = F z
  calc
    _ = F w + C (z-w) * (F 1 - F 0) := by rw [hA,hD]; ring
    _ = F z := by rw [h.affine z,h.affine w,map_sub]; ring
end Koala73.Slices.Orbit.Paired7101
end
end

/- DualJoint71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol FrobeniusLocator
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
variable {u : Words} {M : P1.ModelAt 11304 u ∅}
theorem code_bound {P : Polynomial K} (hp : P.degree < P0.k) : P.natDegree ≤ 131071 := by
  by_cases he : P = 0
  · rw [he,natDegree_zero]; decide
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr hp)
theorem reduced_bound (M : P1.ModelAt 11304 u ∅) : M.Q.natDegree ≤ M.E.natDegree := by
  by_cases he : M.Q = 0
  · rw [he,natDegree_zero]; exact Nat.zero_le _
  exact (natDegree_lt_natDegree he M.offset_proper).le
theorem nojoint (H : Realizes r B V F a w M) (hb : 0 < B.natDegree)
    {S : Finset I} (hs : 178373 ≤ S.card) :
    ¬(ExtendsOn P1.node (u 0) P0.k S ∧ ExtendsOn P1.node (u 1) P0.k S) := by
  rintro ⟨⟨P,hp,hx⟩,⟨Q,hq,hy⟩⟩
  let W := M.A₀ * Q - M.A₁ * (P + C M.shift * Q)
  have hd : M.E * W = M.A₀ * M.Q := by
    apply sub_eq_zero.mp
    by_contra hn
    have hsz : S.card ≤ (M.E * W - M.A₀ * M.Q).natDegree := by
      apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn P1.node.injective.injOn
      intro i hi
      have h0 := M.first_word i (Finset.notMem_empty _)
      have h1 := M.second_word i (Finset.notMem_empty _)
      rw [H.plane₀,eval_zero,sub_zero] at h0
      rw [H.plane₁,eval_zero,sub_zero] at h1
      simp only [W,eval_sub,eval_add,eval_mul,eval_C,hx i hi,hy i hi]
      linear_combination M.A₀.eval (P1.node i) * h1 - M.A₁.eval (P1.node i) * h0
    have hmax := M.height_bound
    unfold P0.amplitudeDegree at hmax
    have hc : (P + C M.shift * Q).natDegree ≤ 131071 :=
      (natDegree_add_le ..).trans (max_le (code_bound hp) ((natDegree_C_mul_le ..).trans (code_bound hq)))
    have hW : W.natDegree ≤ 142375 := by
      apply (natDegree_sub_le ..).trans
      exact max_le (natDegree_mul_le.trans (by have := code_bound hq; omega))
        (natDegree_mul_le.trans (by omega))
    have hq' := reduced_bound M
    have hu : (M.E * W - M.A₀ * M.Q).natDegree ≤ 153679 := by
      apply (natDegree_sub_le ..).trans
      exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
    omega
  have he := (M.first_amplitude_unit.mul_left M.offset_reduced).symm.isUnit_of_dvd
    (show M.E ∣ M.A₀ * M.Q from ⟨W,hd.symm⟩)
  have hz := natDegree_eq_zero_of_isUnit he
  rw [H.norm,natDegree_normalize] at hz
  omega
end Koala73.Slices.Orbit.Paired7101
end
end

/- DualMark71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w z : K}
variable {u : Words} {M : P1.ModelAt 11304 u ∅}
variable (h : Chord r g t B V F a w) (H : Realizes r B V F a w M)
include H in
theorem overhead : M.overhead = (B.natDegree : ℤ) - a := by
  have := H.fee
  rw [P1.ModelAt.overhead,H.norm,natDegree_normalize]
  omega
include h H
theorem quotient (hz : z ∈ t) :
    ∃ P : Polynomial K, M.E * P = C (M.label z) * M.Q + M.factor * M.amplitude z * g z ∧
      P.degree < P0.k := by
  have hd : M.E ∣ C (M.label z) * M.Q + M.factor * M.amplitude z * g z := by
    rw [H.amplitude,P1.ModelAt.label,H.start]
    have h₀ : M.E ∣ C (z-w) * V + F z * g z := by rw [H.norm]; exact normalize_dvd_iff.mpr (h.residue z hz)
    have h₁ : M.E ∣ C (z-w) * (M.E * (V / M.E)) :=
      dvd_mul_of_dvd_right (dvd_mul_right ..) _
    convert dvd_sub h₀ h₁ using 1
    linear_combination C (z-w) * H.residue
  obtain ⟨P,hP⟩ := hd
  refine ⟨P,hP.symm,?_⟩
  by_cases hn : P = 0
  · rw [hn,degree_zero]; exact WithBot.bot_lt_coe _
  have he : M.E.natDegree = B.natDegree := by rw [H.norm,natDegree_normalize]
  have hq := (natDegree_C_mul_le (M.label z) M.Q).trans (reduced_bound M)
  have h₀ : (M.factor * M.amplitude z * g z).natDegree ≤ 131071+B.natDegree := by
    rw [H.amplitude]
    apply natDegree_mul_le.trans
    rw [h.height z hz]
    have := h.price
    have := h.degree z hz
    omega
  have hm := natDegree_add_le (C (M.label z) * M.Q) (M.factor * M.amplitude z * g z)
  rw [hP,natDegree_mul M.E_monic.ne_zero hn] at hm
  apply (natDegree_lt_iff_degree_lt hn).mp
  change P.natDegree < 131072
  omega
theorem mark (hz : z ∈ t) (hm : 178373 ≤ (marks r (g z)).card) :
    Nonempty (P1.MarkAt (A:=178373) M z (g z)) := by
  obtain ⟨P,hP,hk⟩ := quotient h H hz
  have hh (i : I) (hi : i ∈ marks r (g z)) : (g z).eval (P1.node i) = M.word i := by
    rw [H.word]
    exact (Finset.mem_filter.mp hi).2
  have hh' (i : I) (hi : i ∈ marks r (g z)) : P.eval (P1.node i) = u 0 i + z * u 1 i := by
    apply mul_left_cancel₀ (M.E_nodes i)
    have he := congrArg (fun T : Polynomial K => T.eval (P1.node i)) hP
    simp only [P1.ModelAt.amplitude,P1.ModelAt.label,eval_mul,eval_add,eval_C,hh i hi] at he
    have h0 := M.first_word i (Finset.notMem_empty _)
    have h1 := M.second_word i (Finset.notMem_empty _)
    rw [H.plane₀,eval_zero,sub_zero] at h0
    rw [H.plane₁,eval_zero,sub_zero] at h1
    linear_combination he - h0 - (z-M.shift) * h1
  let bad : P1.BadMarkAt 178373 u z := ⟨marks r (g z),P,hm,hk,hh',nojoint H h.width hm⟩
  refine ⟨bad,by simp,h.fixed z hz,Or.inr ?_,hh,?_,?_⟩
  · rw [overhead H]
    change _ ≤ (131072 : ℤ) - 1 + _
    have := h.degree _ hz
    have := h.price
    omega
  · have he := (h.clean z hz).symm.of_isCoprime_of_dvd_right
      (show M.E ∣ B from H.norm.symm ▸ normalize_dvd_iff.mpr (dvd_refl B))
    rw [←H.amplitude] at he
    exact he.of_mul_left_right
  · rw [P1.ModelAt.decoder,H.plane₀,H.plane₁,mul_zero,sub_zero,sub_zero]
    change M.E * P - _ = _
    rw [hP,add_sub_cancel_left]
end Koala73.Slices.Orbit.Paired7101
end
end


noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem family (h : Chord r g t B V F a w) (hb : B.natDegree+a ≤ 11243)
    (hm : ∀ z ∈ t, 178373 ≤ (marks r (g z)).card) :
    ∃ (u : Words) (M : P1.ModelAt 11304 u ∅) (U : P1.FamilyAt 178373 M t),
    Realizes r B V F a w M ∧ M.E.natDegree = B.natDegree ∧
    M.overhead = (B.natDegree : ℤ)-a ∧ U.scalar = g ∧ M.word = r := by
  obtain ⟨u,M,H⟩ := model h (by omega)
  let U : P1.FamilyAt 178373 M t :=
    ⟨g,fun z hz => (mark h H hz (hm z hz)).some,h.inj⟩
  exact ⟨u,M,U,H,by rw [H.norm,Polynomial.natDegree_normalize],overhead H,rfl,H.word⟩
end Koala73.Slices.Orbit.Paired7101
end
