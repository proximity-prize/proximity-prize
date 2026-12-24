-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart127
import Mathlib.LinearAlgebra.Matrix.Nonsingular

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
theorem run_term (a : K) (e : Powers) (hf : (f z).natDegree ≤ 131071) :
    (run f z (monomial e a)).natDegree ≤ e 0 + 131071*(e 3+e 4) := by
  have hg : (primeMap f z).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans hf
  rw [term]
  simp only [run,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
  refine (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
  change ((Polynomial.X:Polynomial K)^e 0).natDegree +
    (Polynomial.C z^e 1*(Polynomial.C (σ z)^e 2*(f z^e 3*primeMap f z^e 4))).natDegree ≤ _
  rw [Polynomial.natDegree_X_pow]
  refine Nat.add_le_add_left ?_ _
  rw [←map_pow,←map_pow]
  refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_le ..).trans
    (Polynomial.natDegree_mul_le.trans ?_))
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow,mul_comm 131071,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.mul_le_mul_left _ hg)
theorem run_degree (hf : (f z).natDegree ≤ 131071) (hs : F ∈ Source r) :
    (run f z F).natDegree < tally := by
  rw [F.as_sum,map_sum]
  apply lt_of_le_of_lt _ (show tally-1 < tally by decide +kernel)
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  exact (run_term _ _ hf).trans (Nat.le_sub_one_of_lt (((mem_restrictSupport_iff K).mp hs he).1))
theorem run_zero (h : Marked u f s P Q R) (hf : F ∈ Source r)
    (hm : repeats u (row P Q R) F) (z : K) (hz : z ∈ s) : run f z F = 0 := by
  apply zero_by_contacts (m:=7) P1.node (zeros u f z)
  · intro i hi;exact repeated hi (run_row h hz) hm
  · exact (run_degree (Soft.poly_bound h.family z hz) hf).trans_le
      (Nat.mul_le_mul_left 7 (h.family.mass z hz))
theorem fine_width (h : Marked u f s P Q R) : widthPair P Q ≤ 21904 := by
  by_contra! hn
  obtain ⟨F,hf,hne,hm⟩ := interpolate u h.red hn
  exact impossible h hne hf (run_zero h hf hm)
theorem small_width (h : Marked u f s P Q R) : widthPair P Q ≤ 22737 :=
  (fine_width h).trans (by decide)
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
def funOf (P : Form3) : Decoders := fun z => value z P
theorem priced (s : Finset K) (P : Form3) (h : degreeOf 1 P + degreeOf 2 P ≤ a) :
    Cost s a (funOf P) := by
  apply Cost.of_coeff
  intro i
  let T := (layers P).coeff i
  have hd : T.totalDegree ≤ a := by
    apply Finset.sup_le
    intro e he
    have h₀ : e 0 ≤ degreeOf 1 P := (le_degreeOf_of_mem_support 0 he).trans
      (degreeOf_coeff_finSuccEquiv P 0 i)
    have h₁ : e 1 ≤ degreeOf 2 P := (le_degreeOf_of_mem_support 1 he).trans
      (degreeOf_coeff_finSuccEquiv P 1 i)
    change Finsupp.degree e ≤ _
    rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
    simpa [Fin.sum_univ_succ] using (Nat.add_le_add h₀ h₁).trans h
  let j : Fin 2 → Fin 6 := ![0,1]
  refine ⟨rename j T,(totalDegree_rename_le ..).trans hd,?_⟩
  intro z hz
  have he : orbit z ∘ j = ![z,σ z] := by
    funext k
    fin_cases k
    · exact first z
    · exact second z
  change _ = (value z P).coeff i
  rw [eval_rename,he,value_apply,Polynomial.coeff_map]
  rfl
theorem affine (h : Marked u f s P Q R) : degreeOf 1 P = 0 ∧ degreeOf 2 P ≤ 1 ∧
    degreeOf 1 Q ≤ 1 ∧ degreeOf 2 Q = 0 ∧ degreeOf 1 R ≤ 1 ∧ degreeOf 2 R ≤ 1 := by
  have ha := h.affine (Cut.small_width h) 0
  have hb := h.affine (Cut.small_width h) 1
  exact ⟨ha.1,hb.2.1,ha.2.2.1,hb.1,ha.2.2.2,hb.2.2.2⟩
theorem norm_bound (h : Marked u f s P Q R) :
    (s.filter (fun z => det (funOf P) (funOf Q) z ≠ 0)).card ≤ level := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := affine h
  exact det_bound h.family (priced s _ (by omega)) (priced s _ (by omega))
    (priced s R (by omega)) h.law
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
def regular (P : Form3) (z : K) := value z P ≠ 0 ∧ (value z P).natDegree = degreeOf 0 P
def drops (s : Finset K) (P : Form3) := s.filter fun z => ¬regular P z
theorem drops_bound (h : thin 1 P) (hn : P ≠ 0) (s : Finset K) :
    (drops s P).card ≤ 1+p*1 := by
  let j := degreeOf 0 P
  let r := (layers P).coeff j
  have h₀ : degreeOf 0 r ≤ 1 := (degreeOf_coeff_finSuccEquiv P 0 j).trans h.1
  have h₁ : degreeOf 1 r ≤ 1 := (degreeOf_coeff_finSuccEquiv P 1 j).trans h.2
  have hr : r ≠ 0 := by
    have hl : layers P ≠ 0 := (map_ne_zero_iff _ layers.injective).mpr hn
    unfold r j
    rw [←natDegree_finSuccEquiv]
    exact Polynomial.leadingCoeff_ne_zero.mpr hl
  have he : encode r ≠ 0 := fun h => hr (encode_zero r (h₀.trans_lt (by decide)) h)
  refine le_trans ?_ ((encode_degree r).trans (Nat.add_le_add h₀ (Nat.mul_le_mul_left _ h₁)))
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
  intro z hz
  change ((Polynomial.evalRingHom z).comp encode) r = 0
  rw [point_eq]
  by_contra hne
  have hc : (value z P).coeff j ≠ 0 := by rw [value_apply,Polynomial.coeff_map];exact hne
  exact (mem_filter.mp hz).2 ⟨fun h => hc (by rw [h,Polynomial.coeff_zero]),
    le_antisymm (value_degree z P) (le_of_not_gt fun h => hc
      (Polynomial.coeff_eq_zero_of_natDegree_lt h))⟩
structure Clean (P Q : Form3) (z : K) : Prop where
  left : regular P z
  right : regular Q z
  same : cycleProd (value z P) 6 = cycleProd (-value z Q) 6
theorem Clean.equal (h : Clean P Q z) : degreeOf 0 P = degreeOf 0 Q := by
  have hl := (cycle_height h.left.1 6).2
  have hr := (cycle_height (neg_ne_zero.mpr h.right.1) 6).2
  rw [h.same,h.left.2] at hl
  rw [Polynomial.natDegree_neg,h.right.2] at hr
  omega
theorem clean (h : Marked u f s P Q R) :
    ∃ t ⊆ s, 117915795889157236 ≤ t.card ∧ ∀ z ∈ t, Clean P Q z := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := affine h
  let A := s.filter (fun z => det (funOf P) (funOf Q) z ≠ 0)
  let D := (A ∪ drops s P) ∪ drops s Q
  have ha : A.card ≤ level := norm_bound h
  have hb := drops_bound ⟨h₁.le.trans (by decide),h₂⟩ h.red.lp s
  have hc := drops_bound ⟨h₃,h₄.le.trans (by decide)⟩ h.red.lq s
  have hd : D.card ≤ level+(1+p*1)+(1+p*1) :=
    (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add ha hb)) hc)
  refine ⟨s \ D,sdiff_subset,?_,?_⟩
  · refine le_trans ?_ (le_card_sdiff _ _)
    exact (show 117915795889157236 ≤ 133021931750570104 - (level+(1+p*1)+(1+p*1))
      by decide +kernel).trans ((Nat.sub_le_sub_right h.large _).trans (Nat.sub_le_sub_left hd _))
  intro z hz
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hz
  unfold D at hn
  simp only [mem_union,A,drops,mem_filter,hs,true_and,not_or,not_not] at hn
  exact ⟨hn.1.2,hn.2,sub_eq_zero.mp hn.1.1⟩
theorem equal_degree (h : Marked u f s P Q R) : degreeOf 0 P = degreeOf 0 Q := by
  obtain ⟨t,_,ht,hc⟩ := clean h
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide) ht)
  exact (hc z hz).equal
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
theorem pin_fixed (h : degreeOf 1 P = 0) (c : K) : pin 1 c P = P := by
  rw [P.as_sum,map_sum]
  refine sum_congr rfl ?_
  intro e he
  have h₁ : e 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support _ he).trans_eq h)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ,h₁]
def num (f : Decoders) (Q R : Form3) (z c : K) :=
  value z (pin 1 c R) - value z (pin 1 c Q)*primeMap f z
theorem width_eq (h : Marked u f s P Q R) : widthPair P Q = degreeOf 0 P := by
  rw [widthPair,←equal_degree h,max_self]
theorem num_degree (h : Marked u f s P Q R) (hz : z ∈ s) (c : K) :
    (num f Q R z c).natDegree ≤ 131071+degreeOf 0 P := by
  have hd := h.height
  rw [width_eq h] at hd
  have hg : (primeMap f z).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans
    (Soft.poly_bound h.family z hz)
  refine (Polynomial.natDegree_sub_le ..).trans (max_le
    ((value_degree _ _).trans ((pin_mono _ _ _ _).trans hd))
    (Polynomial.natDegree_mul_le.trans ?_))
  rw [add_comm 131071,equal_degree h]
  exact Nat.add_le_add ((value_degree _ _).trans (pin_mono _ _ _ _)) hg
theorem num_hit (h : Marked u f s P Q R) (hz : z ∈ s)
    (hi : i ∈ zeros u f z) (c : K) :
    Polynomial.eval (P1.node i) (num f Q R z c) =
      Polynomial.eval (P1.node i) (value z P) * (u 0 i + c*u 1 i) := by
  have he := congrArg (point z) (congrArg (pin 0 c) (h.marked z hz i hi))
  have hx : point z (pin 0 c (feed u i)) = u 0 i + c*u 1 i := by simp [point,feed]
  have hy : point z (pin 0 c (feed' u i)) = (u 0 i + z*u 1 i)^p := by
    change _ = σ (u 0 i+z*u 1 i)
    simp [point,feed']
  have hf : Polynomial.eval (P1.node i) (f z) = u 0 i + z*u 1 i :=
    sub_eq_zero.mp (mem_filter.mp hi).2
  simp only [defect,map_sub,map_add,map_mul,map_zero,hx,hy,←commute] at he
  rw [show (0:Fin 2).succ = 1 from rfl,pin_fixed (affine h).1] at he
  rw [num,Polynomial.eval_sub,Polynomial.eval_mul,eval_value,eval_value,eval_value,
    primeMap,Soft.Twist.conjugate,hf]
  exact sub_eq_iff_eq_add.mpr (sub_eq_zero.mp he).symm
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
open FrobeniusLocator
structure Lift (u : Words) (f : Decoders) (z : K) (L : Polynomial K) where
  U : Polynomial K
  V : Polynomial K
  left : U.natDegree ≤ 131071 + L.natDegree
  right : V.natDegree ≤ 131071 + L.natDegree
  x : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) U = Polynomial.eval (P1.node i) L * u 0 i
  y : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) V = Polynomial.eval (P1.node i) L * u 1 i
def lift (h : Marked u f s P Q R) (hz : z ∈ s) (hp : regular P z) :
    Lift u f z (value z P) where
  U := num f Q R z 0
  V := num f Q R z 1 - num f Q R z 0
  left := (num_degree h hz _).trans_eq (by rw [hp.2])
  right := (Polynomial.natDegree_sub_le ..).trans
    ((max_le (num_degree h hz 1) (num_degree h hz 0)).trans_eq (by rw [hp.2]))
  x i hi := by rw [num_hit h hz hi,zero_mul,add_zero]
  y i hi := by
    rw [Polynomial.eval_sub,num_hit h hz hi,num_hit h hz hi,one_mul,zero_mul,add_zero,
      mul_add,add_sub_cancel_left]
variable {L U V : Polynomial K}
theorem small_quot (hl : L ≠ 0) (hd : (L*U).natDegree ≤ 131071 + L.natDegree) :
    U.natDegree ≤ 131071 := by
  by_cases hu : U = 0
  · simp [hu]
  rw [Polynomial.natDegree_mul hl hu] at hd
  omega
theorem extend_quot (hl : L ≠ 0) (hd : U.natDegree ≤ 131071 + L.natDegree)
    (hc : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) L ≠ 0)
    (w : I → K)
    (he : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) U = Polynomial.eval (P1.node i) L * w i)
    (hv : L ∣ U) : ExtendsOn P1.node w P1.k (zeros u f z) := by
  obtain ⟨g,rfl⟩ := hv
  refine ⟨g,(Polynomial.natDegree_le_iff_degree_le.mp (small_quot hl hd)).trans_lt
    (WithBot.coe_lt_coe.mpr (by decide)),?_⟩
  intro i hi
  apply mul_left_cancel₀ (hc i hi)
  rw [←Polynomial.eval_mul,he i hi]
theorem Lift.bad (W : Lift u f z L) (h : Family u f s) (hz : z ∈ s)
    (hl : L ≠ 0) (hc : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) L ≠ 0)
    (ha : L ∣ W.U) (hb : L ∣ W.V) : False :=
  h.bad z hz ⟨extend_quot hl W.left hc _ W.x ha,extend_quot hl W.right hc _ W.y hb⟩
theorem positive (h : Marked u f s P Q R) : 1 ≤ degreeOf 0 P := by
  obtain ⟨t,hs,ht,hc⟩ := clean h
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide) ht)
  have hl := (hc z hz).left
  by_contra! hn
  have he : (value z P).natDegree = 0 := hl.2.trans (by omega)
  obtain ⟨a,ha⟩ := Polynomial.natDegree_eq_zero.mp he
  have hh : a ≠ 0 := fun h' => hl.1 (by rw [←ha,h',map_zero])
  have hn' : IsUnit (value z P) := ha ▸ (isUnit_iff_ne_zero.mpr hh).map Polynomial.C
  exact (lift h (hs hz) hl).bad h.family (hs hz) hl.1
    (fun i _ => by rw [←ha,Polynomial.eval_C];exact hh) hn'.dvd hn'.dvd
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
def collapse : (MvPolynomial (Fin 2) E) →+* Polynomial E :=
  eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X^p]
def diagonal (z : E) : (MvPolynomial (Fin 2) E) →+* E := eval ![z, z^p]
theorem diagonal_eq (z : E) :
    (Polynomial.evalRingHom z).comp collapse = diagonal z := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [collapse,diagonal]
  · intro i
    fin_cases i <;> simp [collapse,diagonal]
def scaleIdx (m : Fin 2 →₀ ℕ) := m 0 + p*m 1
theorem collapse_term (m : Fin 2 →₀ ℕ) (a : E) :
    collapse (monomial m a) = Polynomial.C a * Polynomial.X^scaleIdx m := by
  unfold collapse
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ,scaleIdx,pow_add,pow_mul]
theorem collapse_sum (r : (MvPolynomial (Fin 2) E)) :
    collapse r = ∑ m ∈ r.support, Polynomial.C (r.coeff m) * Polynomial.X^scaleIdx m := by
  conv_lhs => rw [r.as_sum,map_sum]
  exact sum_congr rfl (fun m _ => collapse_term m _)
variable [Nontrivial E]
theorem collapse_degree (r : (MvPolynomial (Fin 2) E)) :
    (collapse r).natDegree ≤ degreeOf 0 r + p*degreeOf 1 r := by
  rw [collapse_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  refine (Polynomial.natDegree_C_mul_le ..).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.add_le_add (degreeOf_le_iff.mp le_rfl _ hm)
    (Nat.mul_le_mul_left _ (degreeOf_le_iff.mp le_rfl _ hm))
theorem scaleIdx_inj (m n : Fin 2 →₀ ℕ) (hm : m 0 < p) (hn : n 0 < p)
    (he : scaleIdx m = scaleIdx n) : m = n := by
  unfold scaleIdx p at *
  ext i; fin_cases i
  · change m 0 = n 0;omega
  · change m 1 = n 1;omega
theorem collapse_zero (r : (MvPolynomial (Fin 2) E)) (hr : degreeOf 0 r < p) (he : collapse r = 0) :
    r = 0 := by
  apply MvPolynomial.ext
  intro m
  change r.coeff m = 0
  by_contra hn
  have hm := mem_support_iff.mpr hn
  have hx := congrArg (fun q : Polynomial E => q.coeff (scaleIdx m)) he
  rw [collapse_sum] at hx
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hx
  rw [sum_eq_single_of_mem m hm] at hx
  · simp [Polynomial.coeff_C_mul] at hx; exact hn hx
  intro n hne hnm
  have he' : scaleIdx m ≠ scaleIdx n := by
    intro eq
    exact hnm (scaleIdx_inj m n ((degreeOf_le_iff.mp le_rfl _ hm).trans_lt hr)
      ((degreeOf_le_iff.mp le_rfl _ hne).trans_lt hr) eq).symm
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right he',mul_zero]
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
def coef (φ : Form3 →+* E) : K →+* E := φ.comp C
def read (φ : Form3 →+* E) : Polynomial K →+* E :=
  Polynomial.eval₂RingHom (coef φ) (φ (MvPolynomial.X 0))
def freeze (φ : Form3 →+* E) : Form3 →+* MvPolynomial (Fin 2) E :=
  eval₂Hom (C.comp (coef φ)) ![C (φ (MvPolynomial.X 0)),MvPolynomial.X 0,MvPolynomial.X 1]
def thaw (φ : Form3 →+* E) : MvPolynomial (Fin 2) E →+* E :=
  eval ![φ (MvPolynomial.X 1), φ (MvPolynomial.X 2)]
theorem thaw_freeze (φ : Form3 →+* E) (P : Form3) : thaw φ (freeze φ P) = φ P := by
  suffices (thaw φ).comp (freeze φ) = φ from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [thaw,freeze,coef]
  · intro i; fin_cases i <;> simp [thaw,freeze]
theorem realize (φ : Form3 →+* E) (z : K) (P : Form3) :
    diagonal (coef φ z) (freeze φ P) = read φ (value z P) := by
  suffices (diagonal (coef φ z)).comp (freeze φ) = (read φ).comp (value z)
      from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [diagonal,freeze,value_C,read]
  · intro j
    induction j using Fin.cases with
    | zero =>
      rw [RingHom.comp_apply,RingHom.comp_apply,value_apply,layers,finSuccEquiv_X_zero,
        Polynomial.map_X]
      simp [read,diagonal,freeze]
    | succ j =>
      rw [RingHom.comp_apply,RingHom.comp_apply,value_X]
      fin_cases j <;> simp [diagonal,freeze,read,coord,σ,frobenius_def]
      rw [←map_pow Polynomial.C,Polynomial.eval₂_C,map_pow]
theorem freeze_const (φ : Form3 →+* E) (P : Form3) (h₁ : degreeOf 1 P = 0)
    (h₂ : degreeOf 2 P = 0) : freeze φ P = C (φ P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro e he
  have hl (i : Fin 3) (hh : degreeOf i P = 0) :
      e i = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support i he).trans_eq hh)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ,freeze,coef,hl 1 h₁,hl 2 h₂]
theorem freeze_degree [Nontrivial E] (φ : Form3 →+* E) (P : Form3) (i : Fin 2) :
    degreeOf i (freeze φ P) ≤ degreeOf i.succ P := by
  conv_lhs => rw [P.as_sum,map_sum]
  apply (degreeOf_sum_le ..).trans
  refine Finset.sup_le ?_
  intro e he
  rw [freeze,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp only [RingHom.comp_apply,Fin.prod_univ_succ,Finset.prod_empty,
    Finset.univ_eq_empty,Fin.isValue,mul_one]
  have hl := le_degreeOf_of_mem_support i.succ he
  refine (degreeOf_C_mul_le ..).trans ((degreeOf_mul_le ..).trans
    ((Nat.add_le_add (degreeOf_pow_le ..) ((degreeOf_mul_le ..).trans
      (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)))).trans ?_))
  fin_cases i <;> simpa [degreeOf_X] using hl
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem fixed_zero {D : Form3} (φ : Form3 →+* E) (h : Marked u f s P Q R)
    (hd : D ∣ P) (hd' : D ∣ Q) (hz : φ D = 0) :
    freeze φ P = 0 ∧ freeze φ Q = 0 := by
  have ha : degreeOf 1 D = 0 := by
    obtain ⟨L,he⟩ := hd
    have hx := (affine h).1
    rw [he,degreeOf_mul_eq (left_ne_zero_of_mul (he ▸ h.red.lp : D * L ≠ 0))
      (right_ne_zero_of_mul (he ▸ h.red.lp : D * L ≠ 0))] at hx
    omega
  have hb : degreeOf 2 D = 0 := by
    obtain ⟨L,he⟩ := hd'
    have hx := (affine h).2.2.2.1
    rw [he,degreeOf_mul_eq (left_ne_zero_of_mul (he ▸ h.red.lq : D * L ≠ 0))
      (right_ne_zero_of_mul (he ▸ h.red.lq : D * L ≠ 0))] at hx
    omega
  have hh := freeze_const φ D ha hb
  rw [hz,map_zero] at hh
  exact ⟨zero_dvd_iff.mp (hh ▸ map_dvd (freeze φ) hd : 0 ∣ freeze φ P),
    zero_dvd_iff.mp (hh ▸ map_dvd (freeze φ) hd' : 0 ∣ freeze φ Q)⟩
theorem forces [IsDomain E] (φ : Form3 →+* E) (h : Marked u f s P Q R)
    (hp : freeze φ P = 0) (hq : freeze φ Q = 0) : φ R = 0 := by
  have he (z : K) (hz : z ∈ s) : diagonal (coef φ z) (freeze φ R) = 0 := by
    have ha := (realize φ z P).symm
    have hb := (realize φ z Q).symm
    rw [hp,map_zero] at ha
    rw [hq,map_zero] at hb
    rw [realize,←h.law z hz,map_add,map_mul,map_mul,ha,hb,zero_mul,zero_mul,add_zero]
  have hl := (freeze_degree φ R 0).trans (affine h).2.2.2.2.1
  have hr := (freeze_degree φ R 1).trans (affine h).2.2.2.2.2
  rw [←thaw_freeze φ R]
  have hv : collapse (freeze φ R) = 0 := by
    by_contra hn
    have hc := Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
      ((coef φ).injective.injOn (s:=(s : Set K))) (fun z hz => by
        change ((Polynomial.evalRingHom (coef φ z)).comp collapse) _ = 0
        rw [diagonal_eq,he z hz])
    have hn' := h.large.trans (hc.trans
      ((collapse_degree _).trans (Nat.add_le_add hl (Nat.mul_le_mul_left p hr))))
    exact (show ¬133021931750570104 ≤ 1 + p*1 by decide) hn'
  rw [collapse_zero _ (hl.trans_lt (by decide)) hv,map_zero]
theorem coprime (h : Marked u f s P Q R) : IsRelPrime P Q := by
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors h.red.lp).mpr
  intro D hd hd' hp
  let J := Ideal.span ({D} : Set Form3)
  haveI : J.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let φ := Ideal.Quotient.mk J
  have hz : φ D = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (by simp))
  obtain ⟨hp',hq'⟩ := fixed_zero φ h hd hd' hz
  have hr : D ∣ R := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (forces φ h hp' hq'))
  exact hp.not_isUnit (h.red.prim D hd hd' hr)
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem matrix_ne [IsDomain E] {ι M N : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [AddCommGroup N] [Module E M] [Module E N]
    (v : Module.Basis ι E M) (w : Module.Basis ι E N) (g : M →ₗ[E] N)
    (hi : Function.Injective g) : (LinearMap.toMatrix v w g).det ≠ 0 := by
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_col
  apply Matrix.mulVec_injective_iff.mp
  intro x y he
  obtain ⟨x,rfl⟩ := v.equivFun.surjective x
  obtain ⟨y,rfl⟩ := v.equivFun.surjective y
  rw [Module.Basis.equivFun_apply,Module.Basis.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr] at he
  exact congrArg v.equivFun (hi (w.equivFun.injective he))
theorem resultant_ne [IsDomain E] [DecompositionMonoid (Polynomial E)] {F G : Polynomial E}
    (hp : IsRelPrime F G) (hf : F ≠ 0) :
    F.resultant G F.natDegree G.natDegree ≠ 0 := by
  rw [Polynomial.resultant, ← Polynomial.toMatrix_sylvesterMap' F G le_rfl le_rfl]
  apply matrix_ne
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨U,V⟩ he
  have h₀ : F * (V : Polynomial E) + G * (U : Polynomial E) = 0 :=
    congrArg Subtype.val he
  have he' : G * (U : Polynomial E) = -(F * (V : Polynomial E)) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h₀)
  have hd : F ∣ (U : Polynomial E) := hp.dvd_of_dvd_mul_left
    (he'.symm ▸ dvd_neg.mpr (dvd_mul_right _ _))
  have hu : (U : Polynomial E) = 0 := by
    by_contra hne
    have hl := Polynomial.degree_le_of_dvd hd hne
    rw [Polynomial.degree_eq_natDegree hf] at hl
    exact (not_lt.mpr hl) (Polynomial.mem_degreeLT.mp U.property)
  rw [hu,mul_zero,add_zero] at h₀
  exact Prod.ext (Subtype.ext hu) (Subtype.ext ((mul_eq_zero.mp h₀).resolve_left hf))
def deltaSeed (P Q : Form3) : Form2 :=
  (layers P).resultant (layers Q) (layers P).natDegree (layers Q).natDegree
theorem deltaSeed_ne (h : Marked u f s P Q R) : deltaSeed P Q ≠ 0 := by
  apply resultant_ne
  · intro d hd hd'
    have hp : layers.symm d ∣ P := by simpa using map_dvd layers.symm hd
    have hq : layers.symm d ∣ Q := by simpa using map_dvd layers.symm hd'
    simpa using ((coprime h) hp hq).map layers
  · exact (map_ne_zero_iff layers layers.injective).mpr h.red.lp
end Koala73.Slices.Orbit
end
end
