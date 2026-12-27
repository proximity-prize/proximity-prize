import ProximityPrize.SubmissionLower.LiftGate
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Lift.Dichotomy
open Polynomial Finset K1_14 K1_14_1
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (hasse2 hasse2_mul)
open scoped Classical

/-- A single copy of a factor clears the first two logarithmic derivatives
    of every positive power, with one copy per order. -/
private theorem clear_pow (P : Polynomial L) (hp : P ≠ 0) (n : ℕ) : Clears (P^n) P := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨one_ne_zero,one_dvd _,one_dvd _⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih.first
    obtain ⟨b,hb⟩ := ih.second
    rw [pow_succ]
    refine ⟨mul_ne_zero ih.regular hp, ⟨a + P.derivative,?_⟩, ⟨b + a*P.derivative + P*hasse2 P,?_⟩⟩
    · rw [derivative_mul]
      linear_combination P*ha
    · rw [hasse2_mul]
      linear_combination P*hb + P*P.derivative*ha

private theorem clear_join {P Q R T : Polynomial L} (p : Clears P R) (q : Clears Q T) :
    Clears (P*Q) (R*T) := by
  obtain ⟨a,ha⟩ := p.first
  obtain ⟨b,hb⟩ := p.second
  obtain ⟨c,hc⟩ := q.first
  obtain ⟨d,hd⟩ := q.second
  refine ⟨mul_ne_zero p.regular q.regular, ⟨T*a+R*c,?_⟩, ⟨T^2*b+R*T*a*c+R^2*d,?_⟩⟩
  · rw [derivative_mul]
    linear_combination T*Q*ha+R*P*hc
  · rw [hasse2_mul]
    linear_combination T^2*Q*hb + R^2*P*hd + R*T^2*Q.derivative*ha + R*T*P*a*hc

private theorem clear_prod (S : Finset L) (f : L → L) (e : L → ℕ) :
    Clears (∏ x ∈ S, (Polynomial.X - Polynomial.C (f x))^e x) (∏ x ∈ S, (Polynomial.X - Polynomial.C (f x))) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact ⟨one_ne_zero,one_dvd _,one_dvd _⟩
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact clear_join (clear_pow _ (X_sub_C_ne_zero _) _) ih

private theorem split_from_roots (s : Finset L) (e : L → ℕ) (f : L → L)
    (hf : Function.Injective f) {b C₀ : ℕ} {H : Polynomial L}
    (hprod : H = ∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))^e x)
    (hc : H.natDegree+2*s.card ≤ C₀)
    (hb : H.natDegree ≤ b + (s.filter fun x => e x = 1).card) : SplitAt H C₀ b := by
  let s₁ := s.filter fun x => e x = 1
  let s₂ := s.filter fun x => ¬e x = 1
  let K₀ := ∏ x ∈ s₂, (Polynomial.X - Polynomial.C (f x))^e x
  have hK : H = K₀ * ∏ y ∈ s₁.image f, (Polynomial.X - Polynomial.C y) := by
    rw [prod_image hf.injOn,mul_comm,hprod]
    symm
    refine Eq.trans ?_ (prod_filter_mul_prod_filter_not s (fun x => e x = 1)
      (fun x => (Polynomial.X - Polynomial.C (f x))^e x))
    apply congrArg (· * K₀)
    refine prod_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2,pow_one]
  have hclr : Clears H (∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))) := hprod.symm ▸ clear_prod s f e
  refine ⟨_,K₀,s₁.image f,hclr,(monic_prod_X_sub_C f s).ne_zero,?_,?_,hK,?_⟩
  · rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C (f x))]
    simpa only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one] using hc
  · have hne : K₀ ≠ 0 := by
      intro h
      exact hclr.regular (by rw [hK,h,zero_mul])
    have ht := congrArg natDegree hK
    rw [natDegree_mul hne (monic_prod_X_sub_C (fun y : L => y) (s₁.image f)).ne_zero,
        natDegree_prod_of_monic (s₁.image f) (fun y => Polynomial.X - Polynomial.C y) (fun y _ => monic_X_sub_C y)] at ht
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_image_of_injective _ hf] at ht
    change H.natDegree ≤ b + s₁.card at hb
    omega
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    unfold K₀
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun z hz => ?_
    have hne : x ≠ z := fun he => (mem_filter.mp hz).2 (he ▸ (mem_filter.mp hx).2)
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hf.ne hne))

private theorem both_splits (H : Polynomial L) (hm : H.Monic) (m : ℕ) :
    (∀ φ : L →+* L, SplitAt (H.map φ) (3*H.natDegree) (H.natDegree-m)) ∨
    (∀ φ : L →+* L, SplitAt (H.map φ) (2*H.natDegree+m-1) H.natDegree) := by
  let s := H.roots.toFinset
  let e := fun x => H.roots.count x
  let t := s.filter fun x => e x = 1
  have hd : ∑ x ∈ s, e x = H.natDegree :=
    (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
  have hP : ∀ (φ : L →+* L), H.map φ = ∏ x ∈ s, (Polynomial.X - Polynomial.C (φ x))^e x := by
    intro φ
    have h := (IsAlgClosed.splits H).eq_prod_roots
    rw [hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at h
    conv_lhs => rw [h]
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  have he (x : L) (hx : x ∈ s) : 0 < e x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  have hsmall : s.card ≤ H.natDegree := by
    rw [←hd]
    simpa only [sum_const,smul_eq_mul,mul_one] using (sum_le_sum (s:=s) (f:=fun _ => (1:ℕ)) he)
  by_cases ht : m ≤ t.card
  · left
    intro φ
    refine split_from_roots s e φ φ.injective (hP φ) ?_ ?_
    · rw [natDegree_map_eq_of_injective φ.injective]; omega
    · rw [natDegree_map_eq_of_injective φ.injective]
      change H.natDegree ≤ H.natDegree-m + t.card
      omega
  · have hlow : 2*s.card ≤ H.natDegree + t.card := by
      have he' : ∑ _x ∈ s, (2:ℕ) ≤ ∑ x ∈ s, (e x + if e x = 1 then 1 else 0) := by
        exact sum_le_sum fun x hx => by have := he x hx; split <;> omega
      rw [sum_add_distrib,←sum_filter,hd] at he'
      simpa [t,mul_comm] using he'
    right
    intro φ
    refine split_from_roots s e φ φ.injective (hP φ) ?_ ?_ <;>
      rw [natDegree_map_eq_of_injective φ.injective] <;> omega

open Paired7101
open Koala73.Slices.Soft.Twist (σ)

variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a h : ℕ} {w : K}

set_option maxHeartbeats 210000
def splitMap (i : Fin 2) : L →+* L := if i=0 then RingHom.id L else frobenius L K1.p
theorem twist_map_eq : (frobenius L K1.p).comp (algebraMap K L) =
    (algebraMap K L).comp σ := by
  apply RingHom.ext
  intro z
  change (algebraMap K L z)^K1.p = algebraMap K L (z^K1.p)
  exact (_root_.map_pow _ _ _).symm

theorem extAt_lift (i : Fin 2) : (extAt 0 B).map (splitMap i) = extAt i B := by
  fin_cases i
  · exact Polynomial.map_id
  · change (B.map (algebraMap K L)).map (frobenius L K1.p) =
      (B.map σ).map (algebraMap K L)
    rw [Polynomial.map_map,Polynomial.map_map,twist_map_eq]

/-- Both trims use the same roots transported by the action on coefficients. -/
theorem lift_charts (c : Chord r g t B V F a w) (hc : h ≤ B.natDegree) (m : ℕ) :
    ∃ D : PoleData h, Nonempty (CRTLift D) ∧ (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      (∀ z ∈ t, MarkResidues D (z-w) (g z)) ∧
      ((∀ i, SplitAt (D.block i) (3*h) (h-m)) ∨ (∀ i, SplitAt (D.block i) (2*h+m-1) h)) := by
  let D := poles c
  obtain ⟨H,hm,hd,hv⟩ := K1_14.trim (extAt 0 B) h (hc.trans_eq (extdeg 0 B).symm)
  let φ := splitMap
  let T : Fin 2 → Polynomial L := fun i => H.map (φ i)
  have hv' (i) : T i ∣ D.block i := by
    change H.map (φ i) ∣ normalize (extAt i B)
    rw [dvd_normalize_iff,←extAt_lift i]
    exact Polynomial.map_dvd (φ i) hv
  let Q : PoleData h := {
    block := T, offset := D.offset, constant := D.constant, slope := D.slope
    monic := fun i => hm.map (φ i)
    degree := fun i => (natDegree_map_eq_of_injective (φ i).injective H).trans hd
    coprime := (D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
    determinant := fun i => (D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
  refine ⟨Q,P0_10_1.crt_lift Q,?_,?_,?_⟩
  · exact fun j i ht => nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht)
  · intro z hz j
    obtain ⟨ha,hb⟩ := pair c hz j
    exact ⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
  · have hs := both_splits H hm m
    rw [hd] at hs
    exact hs.imp (fun l i => l (φ i)) (fun l i => l (φ i))

end Atlas71.Lift.Dichotomy
end

set_option maxHeartbeats 1500000

namespace Atlas71.Lift.Dichotomy
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit

theorem lift_cases {r : I → K} {g F : Decoders} {t : Finset K}
    {B V : Polynomial K} {a h : ℕ} {w : K}
    (c : Chord r g t B V F a w) (lo : 980 ≤ h) (hi : h ≤ B.natDegree) (cap : h ≤ 5433) :
    HasLift g w t h (45478+h) (3*h) ∨ HasLift g w t h (47294+h) (3*(h-19)) := by
  obtain ⟨D,hc,hn,hr,b⟩ := lift_charts c hi 908
  rcases b with hs | hs
  · exact Or.inl ⟨by omega,by omega,D,hc,hn,hr,h-908,by omega,hs⟩
  · refine Or.inr ⟨by omega,by omega,D,hc,hn,hr,h,by omega,?_⟩
    intro i
    obtain ⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩ := hs i
    exact ⟨R,M,S,h₀,h₁,h₂.trans (by omega),h₃,h₄,h₅⟩

theorem exclude (sea : GoalPacket7101.ExcludeSea 250500000000000000 980 5433)
    (hill : GoalPacket7101.ExcludeHill 250500000000000000 980 5433) :
    GoalPacket7101.ExcludeAt 250500000000000000 980 5433 := by
  intro r g t B V F a w c n u lo hi
  rcases lift_cases (h:=B.natDegree-a) c (by omega) (Nat.sub_le _ _) (by omega) with hs | hr
  · exact sea c n u lo hi hs
  exact hill c n u lo hi hr

end Atlas71.Lift.Dichotomy
