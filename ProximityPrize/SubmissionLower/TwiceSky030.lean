-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky027
import ProximityPrize.SubmissionLower.TwiceSky029
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasCoarse71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
theorem Clocked.parent_bound (H : Clocked N π D Λ) (ht : t ≤ N.T)
    (p : Stage D (panel N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
    (hu : 0 < u) (hs : 0 < s)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π D Λ (d 0) 4 (L i) (z i) (q i) 2 (parentFloor («Z»+u) «Z» s))
    (hz : ∀ i ∈ U, «Z» ≤ z i) :
    Iris71.parentDebit U q z («Z»+u) («Z»+s) ≤ stream (fee4 (clip u s) 0 0 u s) 4 (ratio d) := by
  let U' := U.filter (fun i => z i < min («Z»+u) («Z»+s))
  have hl : U' ⊆ U := filter_subset _ _
  have hx (i) (hi : i ∈ U') : z i < «Z»+u ∧ z i < «Z»+s := lt_min_iff.mp (mem_filter.mp hi).2
  have h₁ := H.sum (L:=L) (U:=U') (low:=fun _ => parentFloor («Z»+u) «Z» s) (k:=fun _ => 2)
    ht p he (fun i hi j hj => hn i (hl hi) j (hl hj)) (fun i hi => hh i (hl hi))
    (by
      intro i hi j hj hk
      interval_cases j
      · exact (hx i hi).2.le
      exact (hx i hi).1.le)
    (by intros;exact le_rfl) (run4_pos (clip_pos hu hs).le le_rfl le_rfl u s)
    (fun i hi => parent_shift hu (hz i (hl hi)) (hx i hi).1 s)
  apply le_of_eq_of_le _ h₁
  unfold Iris71.parentDebit
  refine (sum_subset hl ?_).symm.trans (sum_congr rfl ?_)
  · intro i hi ho
    have he : min («Z»+u) («Z»+s) ≤ z i := le_of_not_gt (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
    rw [max_eq_left (sub_nonpos.mpr he),mul_zero,mul_zero]
  intro i hi
  rw [parent_rise,max_eq_right (sub_nonneg.mpr (hx i hi).1.le),
    max_eq_right (sub_nonneg.mpr (mem_filter.mp hi).2.le)]
theorem Clocked.parent_layer (H : Clocked N π (paddedBox e F lim) Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 4 R d)
    (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hS : 0 < S)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (z i) (q i/S) 2 (parentFloor a «Z» s))
    (hz : ∀ i ∈ U, «Z» ≤ z i) :
    Iris71.parentDebit U q z a («Z»+s) ≤ S *
      (if a-«Z» ≤ s then p.four.r₁ - p.four.r₂ else
        (1-p.four.r₁)+(s/(a-«Z»))*(p.four.r₁-p.four.r₂)) := by
  have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
  have hh' := H.parent_bound (q:=fun i => q i/S) ht p.stage ha (sub_pos.mpr hu) hs hn
    (by simpa only [add_sub_cancel] using hh) hz
  rw [add_sub_cancel,p.stream_parents (sub_pos.mpr hu)] at hh'
  rw [mul_comm S,← div_le_iff₀ hS]
  unfold Iris71.parentDebit at hh' ⊢
  rw [div_eq_mul_inv,sum_mul]
  refine le_of_eq_of_le (Finset.sum_congr rfl ?_) hh'
  intro i _
  ring
end Atlas71.Multi
end
end

/- AtlasPressure71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
def baseTime («Z» B₀ : ℚ) (k : ℕ) := if k = 0 then «Z»-B₀ else «Z»
def share (B₀ : ℚ) (k : ℕ) (r q : ℚ) := if k = 0 then (r+B₀)*B₀*q else r*q
theorem share_nn (hb : 0 ≤ B₀) (hl : 0 ≤ u) (hq : 0 ≤ x) (n : ℕ) :
    0 ≤ share B₀ n u x := by unfold share;split <;> positivity
theorem share_cost (k : ℕ) (hk : k ≤ 1) («Z» : ℚ) (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hl : 0 ≤ x) (hr : x ≤ Iris71.childCap s) (hq : 0 ≤ a) :
    share B₀ k x a * u * min u s * min u (Iris71.childCap s) / Iris71.childCap s ≤
      rise («Z»+u) (baseTime «Z» B₀ k) (childFloor («Z»+u) «Z» s x) a k 4 := by
  interval_cases k
  · simp only [share,baseTime,ite_true]
    rw [curve_rise hu]
    exact Iris71.charge_curve hu.le hs hl hr hb hq
  simp only [share,baseTime,one_ne_zero,ite_false,surface_rise]
  exact Iris71.charge_surface hu.le hs hl hr hq
theorem Clocked.child_bound (H : Clocked N π D Λ) (ht : t ≤ N.T)
    (p : Stage D (panel N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
    (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π D Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i)) (q i) (k i)
      (childFloor («Z»+u) «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ Iris71.childCap s) :
    (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) * u * min u s * min u (Iris71.childCap s) / Iris71.childCap s ≤ stream (endFee u s B₀) 4 (ratio d) := by
  have hz (i : ι) : «Z»-B₀ ≤ baseTime «Z» B₀ (k i) ∧ baseTime «Z» B₀ (k i) ≤ «Z» := by
    unfold baseTime;split <;> constructor <;> linarith
  have hh' := H.sum ht p he hn hh
    (by
      intro i hi j hj _
      apply (hz i).2.trans
      have := hl i hi
      interval_cases j <;> simp [childFloor] <;> linarith)
    (by intro i _;exact le_rfl) (end_factors hu hs hb)
    (fun i hi => child_shift hu hs (hz i).1 (hz i).2 (hk i hi) (hr i hi))
  apply le_trans _ hh'
  rw [div_eq_mul_inv,sum_mul,sum_mul,sum_mul,sum_mul]
  exact sum_le_sum fun i hi => by
    rw [← div_eq_mul_inv]
    exact share_cost _ (hk _ hi) «Z» hu hs hb (hl i hi) (hr i hi) (hh i hi).nonneg
theorem Clocked.child_layer (H : Clocked N π (paddedBox e F lim) Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 4 R d)
    (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i))
      (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ Iris71.childCap s) :
    Iris71.PressureAt R (a-«Z») s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
  have hh' := H.child_bound (ℓ:=ℓ) (k:=k) (q:=q) ht p.stage ha (sub_pos.mpr hu) hs hb hn
    (by simpa only [add_sub_cancel] using hh) hk hl hr
  rw [p.stream_terminal (sub_pos.mpr hu) hb] at hh'
  exact ⟨p.four,hh'⟩
end Atlas71.Multi
end
end

/- AtlasTandem71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset
open scoped Classical
variable {f g : ℕ → ℤ} {a b : ℤ} {n : ℕ}
theorem diff_affine (f : ℕ → ℤ) (a b : ℤ) (d m : ℕ) :
    (diff^[d+1] fun i : ℕ => ((i:ℤ)*a+b)*f i) m =
      ((m:ℤ)*a+b)*(diff^[d+1] f m) + (d+1:ℤ)*a*(diff^[d] f (m+1)) := by
  induction d generalizing m with
  | zero =>
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
    ring
  | succ d ih =>
    rw [Function.iterate_succ_apply',diff,ih,ih]
    simp only [Function.iterate_succ_apply',diff,Nat.cast_succ]
    ring
theorem coeff_affine (h : Coeff f n a) (x y : ℤ) :
    Coeff (fun i : ℕ => (i*x+y)*f i) (n+1) ((n+1:ℤ)*x*a) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  intro m hm
  rw [diff_affine,Function.iterate_succ_apply',diff,hk m hm,hk (m+1) (by omega)]
  ring
theorem coeff_plus (h : Coeff f n a) (h' : Coeff g n b) :
    Coeff (fun i => f i + g i) n (a+b) := by
  have he (d i : ℕ) : (diff^[d] fun i => f i + g i) i = diff^[d] f i + diff^[d] g i := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih => simp only [Function.iterate_succ_apply',diff,ih];ring
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  exact ⟨u+v,fun i hi => by rw [he,hu _ (by omega),hv _ (by omega)]⟩
structure Tandem (f g : ℕ → ℤ) (n : ℕ) (a b : ℤ) : Prop where
  top : Coeff f (n+1) (((n+1).factorial:ℤ)*a)
  lower : Coeff (fun i => f i - g i) n ((n.factorial:ℤ)*b)
theorem Tandem.start (x z : ℤ) :
    Tandem (fun i => i*x+1) (fun i => i*x+1-z) 0 x z := by
  constructor
  · refine ⟨0,fun m _ => ?_⟩
    simp [diff];ring
  · refine ⟨0,fun m _ => ?_⟩
    simp
theorem Tandem.step (h : Tandem f g n a b) (x z : ℤ) :
    Tandem (fun i => (i*x+1)*f i) (fun i => (i*x+1-z)*g i)
      (n+1) (x*a) (x*b+z*a) := by
  constructor
  · convert coeff_affine h.top x 1 using 1
    rw [Nat.factorial_succ (n+1)]
    push_cast;ring
  · have he : (fun i => (i*x+1)*f i-(i*x+1-z)*g i) =
        (fun i => (i*x+(1-z))*(f i-g i)+z*f i) := by funext i;ring
    rw [he]
    convert coeff_plus (coeff_affine h.lower x (1-z)) (scale_coeff h.top z) using 1
    rw [Nat.factorial_succ n];push_cast;ring
def jetCoef (x y : ℕ) : ℤ := 14448^2 * (2*x-y) + 2*14448*73576*y
theorem Tandem.jets (x y : ℕ) :
    Tandem (fun q => (q*14448+1:ℤ)^2 * (q*73576+1))
      (fun q => (q*14448+1-y:ℤ)^2 * (q*73576+1-2*x+y)) 2 (14448^2*73576) (jetCoef x y) := by
  have h := ((Tandem.start 73576 (2*x-y)).step 14448 y).step 14448 y
  convert h using 1 <;> first | funext i;ring | unfold jetCoef;ring | ring
theorem Tandem.none (A : Fin 0 → ℕ) (x y : ℕ) (z : Fin 0 → ℕ) :
    Coeff (tariffPoly A x y z) 2 (2*jetCoef x y) := by
  unfold tariffPoly
  simpa [Nat.factorial] using (Tandem.jets x y).lower
theorem Tandem.one (A : Fin 1 → ℕ) (x y : ℕ) (z : Fin 1 → ℕ) :
    Coeff (tariffPoly A x y z) 3
      (6*(((A 0:ℤ)+1)*jetCoef x y + 2*z 0*(14448^2*73576))) := by
  have hh := ((Tandem.jets x y).step ((A 0:ℤ)+1) (2*z 0)).lower
  convert hh using 1
  · funext q
    simp only [tariffPoly,Fin.prod_univ_one]
    ring
  · norm_num [Nat.factorial]
theorem Tandem.two (A : Fin 2 → ℕ) (x y : ℕ) (z : Fin 2 → ℕ) :
    Coeff (tariffPoly A x y z) 4
      (24*(((A 1:ℤ)+1)*(((A 0:ℤ)+1)*jetCoef x y + 2*z 0*(14448^2*73576)) +
        2*z 1*(((A 0:ℤ)+1)*(14448^2*73576)))) := by
  have hh := (((Tandem.jets x y).step ((A 0:ℤ)+1) (2*z 0)).step
    ((A 1:ℤ)+1) (2*z 1)).lower
  convert hh using 1
  · funext q
    simp only [tariffPoly,Fin.prod_univ_two]
    ring
  · norm_num [Nat.factorial]
end Atlas71.Multi
end
end

/- AtlasRate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8000
noncomputable section
namespace Atlas71.Multi
open Finset Iris71
open scoped Classical
variable {ι : Type} {U : Finset ι} {W b cost a val : ι → ℚ}
variable {G V D C y H «Y» : ℚ}
def charge (G V D C W : ℚ) : ℚ := W * D / (G * V * (C*88024)^2)
def normalized (y D : ℚ) : ℚ := y * 88024 / D
theorem charge_positive (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    {w : ℚ} (hw : 0 ≤ w) : 0 ≤ charge G V D C w := by unfold charge;positivity
theorem cost_normal (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hv : ∀ i ∈ U, charge G V D C (W i) * b i ≤ val i)
    (ha : ∀ i ∈ U, 0 ≤ a i)
    (ht : D * (∑ i ∈ U, a i * val i) ≤ y^2) :
    (∑ i ∈ U, W i * (a i * b i / C^2)) ≤ G * V * normalized y D ^ 2 := by
  let m := G * V * 88024^2 / D
  have he : G * V * normalized y D ^ 2 = m * (y^2 / D) := by
    unfold m normalized
    field_simp
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ hD).mpr (by rw [mul_comm];exact ht)) (by unfold m;positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hh := mul_le_mul_of_nonneg_left (hv i hi)
    (mul_nonneg (show 0 ≤ m by unfold m;positivity) (ha i hi))
  simp only [mul_assoc] at hh
  refine (le_of_eq ?_).trans hh
  unfold m charge
  field_simp
theorem factor_normal (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hv : ∀ i ∈ U, charge G V D C (W i) * b i ≤ val i)
    (ha : ∀ i ∈ U, 0 ≤ a i)
    (ht : D * (∑ i ∈ U, a i * val i) ≤ y^2)
    (hd : «Y» ≤ normalized y D)
    (hq : ∀ i ∈ U, cost i * (cost i - C) ≤ a i * b i)
    (hl : ∀ i ∈ U, cost i / C ≤ normalized y D / «Y» ∨
      (G*C)*(cost i - C) ≤ a i * b i) :
    FactorBill U W (fun i => cost i / C) (fun i => a i * b i / C^2)
      G V (normalized y D) «Y» := by
  refine ⟨hd,?_,?_,cost_normal hG hV hD hC hv ha ht⟩
  · intro i hi
    rw [le_div_iff₀ (sq_pos_of_pos hC)]
    refine (le_of_eq ?_).trans (hq i hi)
    field_simp
  · intro i hi
    exact (hl i hi).imp_right fun h => (le_div_iff₀ (sq_pos_of_pos hC)).mpr
      ((le_of_eq (by field_simp)).trans h)
theorem partial_cost {a b C : ℕ} {v : ℚ} (h : (a:ℚ) * ((a - C:ℕ):ℚ) ≤ v*b) :
    (a:ℚ) * ((a:ℚ) - C) ≤ v*b := by
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans h
  rw [sub_le_iff_le_add]
  exact_mod_cast (show a ≤ a - C + C by omega)
theorem price_normal {k : ℕ} {q : ℕ → ℚ}
    (hD : 0 < D) (h : (∑ i ∈ range k, q i) + H ≤ D) :
    (∑ i ∈ range k, 1/88024 * normalized (q i) D) ≤ 1-H/D := by
  simp only [normalized,div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul]
  field_simp
  linarith
theorem square_normal {«X» «Z» : ℚ}
    (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hw : ∀ i ∈ U, 0 ≤ W i)
    (hv : ∀ i ∈ U, a i ≤ cost i / (C*88024))
    (hn : ∀ i ∈ U, 0 ≤ a i)
    (h : (∑ i ∈ U, charge G V D C (W i) * cost i ^ 2) ≤ H)
    (hb : D * (H + «Z») ≤ «X» ^ 2) :
    (∑ i ∈ U, W i * a i ^ 2) ≤ G*V*((«X»/D)^2-«Z»/D) := by
  have hm : 0 ≤ G*V/D := by positivity
  have hh : H ≤ «X»^2/D-«Z» := by
    rw [le_sub_iff_add_le,le_div_iff₀ hD,mul_comm]
    exact hb
  have he : G*V*((«X»/D)^2-«Z»/D) = G*V/D*(«X»^2/D-«Z») := by field_simp
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans hh) hm)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn _ hi) (hv _ hi) 2) (hw _ hi)).trans_eq ?_
  unfold charge
  field_simp
theorem cost_le_normal {k : ℕ} {q : ℕ → ℕ} {a t z : ℕ} {v l : ℚ} (hC : 0 < C)
    (he : (∑ i ∈ range k, q i) = a) (hv : v ≤ t / (C*88024)) (hl : z / (C*88024) ≤ l) :
    max 0 (v-l-∑ i ∈ range k, 1/88024*((q i:ℚ)/C)) ≤ ((t-z-a:ℕ):ℚ)/(C*88024) := by
  have hpos : 0 < C*88024 := by positivity
  refine max_le (by positivity) ?_
  have hs : (∑ i ∈ range k, 1/88024*((q i:ℚ)/C)) = (a:ℚ)/(C*88024) := by
    rw [← he,Nat.cast_sum]
    simp only [div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul]
    field_simp
  rw [hs]
  refine (sub_le_sub (sub_le_sub hv hl) le_rfl).trans ?_
  rw [← sub_div,← sub_div,div_le_div_iff_of_pos_right hpos,sub_le_iff_le_add,sub_le_iff_le_add]
  exact_mod_cast (show t ≤ t-z-a+a+z by omega)
end Atlas71.Multi
end
end

/- AtlasUnit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type} [Field K] [Fintype σ]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {D w m : ℕ} {A : ι → ℕ}
variable [Fintype ι] [Infinite K] {L : Type} [Field L] [Algebra K L]
variable {φ : MvPolynomial σ K →ₐ[K] L} {n : ℕ}
theorem tariff_match {s : ℤ} (A : ι → ℕ) (hf : f ≠ 0) (hd : Fintype.card σ = n+1)
    (ht : Coeff (tariffPoly A (wt (jetF E) f) (wt (idxF E) f)
      (fun i => wt (seedF E i) f)) n s) :
    2 * price E (paddedBox E K A) n f = s := by
  rw [← price_double E _ hf hd]
  obtain ⟨k,hk⟩ := tariff_formula E A hf
  have h := price_coeff E A (pow_ne_zero 2 hf) hd
  have he := le_antisymm (h.compare ht ⟨k,fun i hi => (hk i hi).le⟩)
    (ht.compare h ⟨k,fun i hi => (hk i hi).ge⟩)
  unfold price mixed;rw [he]
def jetArea (x y : ℕ) : ℚ := (jetCoef x y:ℚ) / 88024^2
def spaceVolume : ℚ := 92151602049024/682029720077824
def spaceMass (d : ℕ) {κ : Type} [Fintype κ] (A : κ → ℕ) :=
  d.factorial * (14448^2*73576*∏ i, (A i+1))
theorem area_formula (x y : ℕ) :
    jetArea x y = 2*14448^2 / 88024^2 * x + 14448*(2*73576-14448)/88024^2 * y := by
  unfold jetArea jetCoef
  push_cast
  ring
theorem area_pos (x y : ℕ) : 0 ≤ jetArea x y := by
  rw [area_formula];exact add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
theorem unit3 {E : (Fin 3 ⊕ Fin 0) ≃ σ} (A : Fin 0 → ℕ) (hf : f ≠ 0) :
    normalized (price E (paddedBox E K A) 2 f) (spaceMass 3 A) =
      jetArea (wt (jetF E) f) (wt (idxF E) f) / spaceVolume := by
  have hd : Fintype.card σ = 2+1 := by rw [← Fintype.card_congr E];simp
  have h := tariff_match E A hf hd (Tandem.none _ _ _ _)
  rw [Int.cast_mul,Int.cast_ofNat] at h
  have he := mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0) h
  rw [he]
  norm_num [normalized,spaceMass,jetArea,spaceVolume,Nat.factorial]
  ring
theorem unit4 {E : (Fin 3 ⊕ Fin 1) ≃ σ} (A : Fin 1 → ℕ) (hf : f ≠ 0) :
    normalized (price E (paddedBox E K A) 3 f) (spaceMass 4 A) =
      3/4 * (jetArea (wt (jetF E) f) (wt (idxF E) f) / spaceVolume) +
      (wt (seedF E 0) f : ℚ)*88024 / (4*((A 0:ℚ)+1)) := by
  have hd : Fintype.card σ = 3+1 := by rw [← Fintype.card_congr E];simp
  have h := tariff_match E A hf hd (Tandem.one _ _ _ _)
  push_cast at h
  rw [show price E (paddedBox E K A) 3 f = _ from (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mpr
    ((mul_comm _ _).trans h)]
  simp only [normalized,spaceMass,Fin.prod_univ_one,jetArea,spaceVolume,Nat.factorial]
  push_cast
  field_simp
  ring
theorem unit5 {E : (Fin 3 ⊕ Fin 2) ≃ σ} (A : Fin 2 → ℕ) (hf : f ≠ 0) :
    normalized (price E (paddedBox E K A) 4 f) (spaceMass 5 A) =
      3/5 * (jetArea (wt (jetF E) f) (wt (idxF E) f) / spaceVolume) +
      (wt (seedF E 0) f : ℚ)*88024 / (5*((A 0:ℚ)+1)) +
      (wt (seedF E 1) f : ℚ)*88024 / (5*((A 1:ℚ)+1)) := by
  have hd : Fintype.card σ = 4+1 := by rw [← Fintype.card_congr E];simp
  have h := tariff_match E A hf hd (Tandem.two _ _ _ _)
  push_cast at h
  rw [show price E (paddedBox E K A) 4 f = _ from (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mpr
    ((mul_comm _ _).trans h)]
  simp only [normalized,spaceMass,Fin.prod_univ_two,jetArea,spaceVolume,Nat.factorial]
  push_cast
  field_simp
  ring
end Atlas71.Multi
end
end

/- AtlasFocus71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
structure Focus (N : Net K σ) (π : A →ₐ[K] B) (e : (Fin 3 ⊕ κ) ≃ τ) (lim : κ → ℕ)
    (Λ : ℚ) (n : ℕ) {μ : ℚ} (rows : Iris71.Layers μ) : Prop where
  clock : Clocked N π (paddedBox e F lim) Λ
  layer : ∀ i < rows.n, 0 < rows.R i → ∃ t d, t ≤ N.T ∧ (t:ℚ)/Λ = rows.level i ∧
    LayerData e lim (liftSystem F π (N.V t)) n (rows.R i) d
theorem Focus.pressure (p : Focus N π e lim Λ 4 rows) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, ∀ a, Site N π (paddedBox e F lim) Λ (spaceMass 4 lim) 4 (L i)
      (baseTime «Z» B₀ (k i)) (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ Iris71.childCap s) :
    Iris71.Pressure rows «Z» s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  intro i hi hr' hv
  obtain ⟨t,d,ht,he,hd⟩ := p.layer i hi hr'
  apply p.clock.child_layer ht hd he hv hs hb hn _ hk hl hr
  intro j hj
  rw [hd.volume]
  exact hh j hj _
theorem Focus.coarse (p : Focus N π e lim Λ 4 rows) (hs : 0 < s) (hz : 0 ≤ «Z») (hS : 0 < S)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, ∀ a, Site N π (paddedBox e F lim) Λ (spaceMass 4 lim) 4 (L i)
      (z i) (q i/S) 2 (parentFloor a «Z» s))
    (hl : ∀ i ∈ U, «Z» ≤ z i) :
    Iris71.CoarseSource rows «Z» s S U q z := by
  refine ⟨?_,hz,hs,?_⟩
  · intro i hi
    simpa [div_mul_cancel₀ _ hS.ne'] using mul_nonneg (hh i hi 0).nonneg hS.le
  intro V hV _ i hi hr hv
  obtain ⟨t,d,ht,he,hd⟩ := p.layer i hi hr
  refine ⟨hd.four,p.clock.parent_layer (L:=L) ht hd he hv hs hS
    (fun i hi j hj => hn i (hV hi) j (hV hj)) ?_ (fun i hi => hl _ (hV hi))⟩
  intro j hj
  rw [hd.volume]
  exact hh j (hV hj) _
end Atlas71.Multi
end
end

/- AtlasPhysicalFocus71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open _root_.Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m a b : ℕ} {U : Submodule L Source2} {P : Source2}
variable {g : Decoders} {t : Finset K} {w z : K} {d : Fin 5 →₀ ℕ}
open Module
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {N : Net Ω (Fin 5)} {G C : ℕ}
def factor (C : ℕ) : ℚ := C * 88024
structure Pattern (U : Submodule L Source2) (h : ℕ) {μ : ℚ} (rows : Iris71.Layers μ) : Prop where
  num : rows.n = horizon h
  weight : rows.scale = (3*(h-19)*88024:ℕ)
  rank : rows.R = levelRank U h
theorem Supply.pattern_first (s : Supply g w t h U) : Pattern U h s.first := ⟨rfl,rfl,rfl⟩
theorem Supply.pattern_second (s : Supply g w t h U) (h' : 1515 ≤ h) :
    Pattern U h (s.second h') := ⟨rfl,rfl,rfl⟩
theorem Scale.factor_pos (r : Scale h a b) : 0 < factor (3*(h-19)*b) := by
  have hh : 0 < h-19 := by have := r.low;omega
  have := r.pos
  unfold factor; positivity
theorem Scale.level (r : Scale h a b) (p : Pattern U h rows) (i : ℕ) :
    ((b*(i+1):ℕ):ℚ)/factor (3*(h-19)*b) = rows.level i := by
  rw [Iris71.Layers.level,p.weight,factor]
  have hh : 0 < h-19 := by have := r.low;omega
  have := r.pos
  push_cast
  field_simp
  <;> ring
theorem Scale.box (r : Scale h a b) (g w t j) :
    (r.net g w t).V j ≤ boxSpace slots Ω 88021 28892 limits := sections_le _ _ _ _ _
variable {τ κ F : Type} [Fintype τ] [Fintype κ] [Field F] [Algebra Ω F]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {lim : κ → ℕ} {n : ℕ}
variable {π : R →ₐ[Ω] MvPolynomial τ F}
theorem Scale.focus (r : Scale h a b) (p : Pattern U h rows)
    (hc : ∀ j, liftSystem F π ((r.net g w t).V j) ≤ boxSpace E F 88021 28892 lim)
    (hd : ∀ i < horizon h, 0 < levelRank U h i →
      ∃ d, LayerData E lim (liftSystem F π (full r g w t i)) n (levelRank U h i) d) :
    Focus (r.net g w t) π E lim (factor (3*(h-19)*b)) n rows := by
  refine ⟨⟨r.factor_pos,fun j _ => box_enlarge E (hc j) (by decide) (by decide) (fun _ => le_rfl)⟩,?_⟩
  intro i hi hr
  rw [p.num] at hi
  rw [p.rank] at hr ⊢
  obtain ⟨d,hd'⟩ := hd _ hi hr
  exact ⟨b*(i+1),d,Nat.mul_le_mul_left b hi,r.level p i,hd'⟩
theorem Supply.eyesS (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (generic slotsS Ω) fourSlots (rest orderS limits) (factor (3*(h-19)*b)) 4 rows :=
  r.focus p (fun j => alignS.box_le (r.box g w t j)) (fun _ hi => s.fourS r hi)
theorem Supply.eyesT (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (generic slotsT Ω) fourSlots (rest orderT limits) (factor (3*(h-19)*b)) 4 rows :=
  r.focus p (fun j => alignT.box_le (r.box g w t j)) (fun _ hi => s.fourT r hi)
theorem Supply.eyesBoth (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (generic slots Ω) threeSlots (rest orderBoth limits) (factor (3*(h-19)*b)) 3 rows :=
  r.focus p (fun j => alignBoth.box_le (r.box g w t j)) (fun _ hi => s.three r hi)
theorem sameSystem (V : System) : liftSystem Ω (AlgHom.id Ω R) V = V := by
  change Submodule.span Ω (V.map LinearMap.id : Set R) = _
  rw [Submodule.map_id,Submodule.span_eq]
theorem Supply.eyesAll (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (AlgHom.id Ω R) slots limits (factor (3*(h-19)*b)) 5 rows :=
  r.focus p (fun j => by rw [sameSystem];exact r.box g w t j) (fun _ hi => by rw [sameSystem];exact s.five r hi)
end Atlas71.Physical
end
end

/- AtlasSlices71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open MvPolynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable {σ ι : Type} [Fintype σ]
variable (e : (Fin 3 ⊕ ι) ≃ σ)
variable (K : Type) [Field K]
theorem box_seed_add (D w : ℕ) (a b : ι → ℕ) :
    boxSpace e K D w (a+b) = boxSpace e K D w a * boxSpace e K 0 0 b := by
  have he : box e D w (a+b) = box e D w a + box e 0 0 b := by
    ext x
    rw [Set.mem_add]
    constructor
    · rintro ⟨hd,hv,hb⟩
      let y := packExp e 0 0 0 (fun i => min (x (seedSlot e i)) (b i))
      have hy : y ≤ x := by
        intro j
        obtain ⟨i,rfl⟩ := e.surjective j
        cases i with
        | inl i =>
          change y (xSlot e i) ≤ _
          fin_cases i <;> simp [y]
        | inr i =>
          change y (seedSlot e i) ≤ x (seedSlot e i)
          simp [y]
      refine ⟨x-y,?_,y,?_,tsub_add_cancel_of_le hy⟩
      · simp only [box,Set.mem_ofPred_eq,Finsupp.tsub_apply,y,pack_jet,pack_seed]
        refine ⟨hd,hv,fun i => ?_⟩
        have h : x (seedSlot e i) ≤ a i + b i := hb i
        omega
      · simp [box,y]
    · rintro ⟨u,⟨hu,hv,hw⟩,v,⟨hx,hy,hz⟩,rfl⟩
      simp only [box,Set.mem_ofPred_eq,Finsupp.add_apply]
      exact ⟨by omega,by omega,fun i => Nat.add_le_add (hw i) (hz i)⟩
  rw [boxSpace,he,restrictSupport_add];rfl
theorem seeds_pow (a : ι → ℕ) (n : ℕ) :
    (boxSpace e K 0 0 a)^n = boxSpace e K 0 0 (fun i => n*a i) := by
  unfold boxSpace
  rw [← restrictSupport_nsmul]
  have he := box_powers e (m:=0) (D:=0) (by decide) a n
  simp only [Nat.mul_zero] at he
  rw [he]
omit [Fintype σ] in
theorem change_id (V : Submodule K (MvPolynomial σ K)) :
    liftSystem K (AlgHom.id K (MvPolynomial σ K)) V = V := by
  change Submodule.span K (V.map LinearMap.id : Set (MvPolynomial σ K)) = _
  rw [Submodule.map_id,Submodule.span_eq]
end Atlas71.Multi
end
end

/- AtlasFaces71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
abbrev wideBox := paddedBox slots Ω limits
abbrev baseBox := paddedBox threeSlots (Generic 2) (rest orderBoth limits)
abbrev leftBox := paddedBox fourSlots (Generic 1) (rest orderS limits)
abbrev rightBox := paddedBox fourSlots (Generic 1) (rest orderT limits)
theorem seedBox (a b : ℕ) :
    boxSpace slots Ω 88024 28896 ![a,b] = «Y» * S^a * T^b := by
  rw [«Y»,S,T,seeds_pow,seeds_pow,← box_seed_add]
  change _ = boxSpace slots Ω 88024 28896 (![0,0]+(fun i => a*(![1,0] i))) *
    boxSpace slots Ω 0 0 (fun i => b*(![0,1] i))
  rw [← box_seed_add]
  congr 1
  funext i; fin_cases i
  · change a = 0+a*1+b*0
    ring
  · change b = 0+a*0+b*1
    ring
theorem full_face : wideBox = «Y» * S^3612000 * T^277200 := by
  rw [← seedBox]
  change boxSpace slots Ω 88024 28896 _ = _
  congr 1
  funext i; fin_cases i <;> rfl
theorem left_face : leftBox = liftSystem (Generic 1) (generic slotsS Ω) («Y» * T^277200) := by
  have he : «Y» * T^277200 = boxSpace slots Ω 88024 28896 ![0,277200] := by
    rw [seedBox,pow_zero,mul_one]
  rw [he,alignS.box_eq]
  change boxSpace fourSlots (Generic 1) 88024 28896 _ = _
  congr 1;funext i;fin_cases i;rfl
theorem right_face : rightBox = liftSystem (Generic 1) (generic slotsT Ω) («Y» * S^3612000) := by
  have he : «Y» * S^3612000 = boxSpace slots Ω 88024 28896 ![3612000,0] := by
    rw [seedBox,pow_zero,mul_one]
  rw [he,alignT.box_eq]
  change boxSpace fourSlots (Generic 1) 88024 28896 _ = _
  congr 1;funext i;fin_cases i;rfl
theorem base_face : baseBox = liftSystem (Generic 2) (generic slots Ω) «Y» := by
  rw [«Y»,alignBoth.box_eq]
  change boxSpace threeSlots (Generic 2) 88024 28896 _ = _
  congr 1;funext i;exact Fin.elim0 i
end Iris71.Geo
end
end

/- AtlasFaceExpand71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
theorem repeat_pair (h : Good U) (g : Good V) : ProperList [U,V] :=
  ((show ProperList [] by simp [ProperList]).cons g).cons h
theorem mixed_plus (hl : ProperList L) (hd : dim J ≤ L.length+1)
    (hu : Good U) (hv : Good V) (n : ℕ) :
    mixed J ((U*V^n)::L) = mixed J (U::L) + (n:ℚ)*mixed J (V::L) := by
  rw [mixed_mul hl hd hu (hv.pow _),mixed_pow hl hd hv]
theorem cross_seed {B : System} (hb : Good B) (hu : Good U) (hv : Good V)
    (hd : dim J = 3) (n : ℕ) :
    mixed J [B,U*V^n,U] = mixed J [U,U,B] + (n:ℚ)*mixed J [U,B,V] := by
  have hf := hu.mul (hv.pow n)
  rw [mixed_perm (I:=J) ((repeat_pair hf hu).cons hb) hd.le (List.Perm.swap (U*V^n) B [U]),
    mixed_plus (repeat_pair hb hu) hd.le hu hv]
  rw [mixed_perm (I:=J) ((repeat_pair hb hu).cons hu) hd.le ((List.Perm.swap U B []).cons U),
    mixed_perm (I:=J) ((repeat_pair hb hu).cons hv) hd.le
      (show [V,B,U].Perm [U,B,V] from ((List.Perm.swap U B []).cons V).trans
        ((List.Perm.swap U V [B]).trans ((List.Perm.swap B V []).cons U)))]
theorem full_seed {B : System} (hb : Good B) (hu : Good U) (hv : Good V)
    (hd : dim J = 3) (n : ℕ) :
    mixed J [B,U*V^n,U*V^n] = mixed J [U,U,B] + 2*n*mixed J [U,B,V] +
      (n:ℚ)^2*mixed J [V,B,V] := by
  let W := U*V^n
  have hf := hu.mul (hv.pow n)
  rw [mixed_perm (I:=J) ((repeat_pair hf hf).cons hb) hd.le (List.Perm.swap W B [W]),
    mixed_plus (repeat_pair hb hf) hd.le hu hv]
  have he : mixed J [U,B,W] = mixed J [B,W,U] :=
    mixed_perm ((repeat_pair hb hf).cons hu) hd.le
      ((List.Perm.swap B U [W]).trans ((List.Perm.swap W U []).cons B))
  have he' : mixed J [V,B,W] = mixed J [W,B,V] :=
    mixed_perm ((repeat_pair hb hf).cons hv) hd.le
      (((List.Perm.swap W B []).cons V).trans ((List.Perm.swap W V [B]).trans ((List.Perm.swap B V []).cons W)))
  rw [he,he']
  dsimp only [W]
  rw [cross_seed hb hu hv hd,mixed_plus (repeat_pair hb hv) hd.le hu hv]
  ring
theorem single_seed {B : System} (hb : Good B) (hu : Good U) (hv : Good V)
    (hd : dim J = 2) (n : ℕ) :
    mixed J [B,U*V^n] = mixed J [U,B] + (n:ℚ)*mixed J [B,V] := by
  rw [mixed_perm (I:=J) (repeat_pair hb (hu.mul (hv.pow n))) hd.le (List.Perm.swap (U*V^n) B []),
    mixed_plus (L:= [B]) (by simpa [ProperList] using hb) hd.le hu hv,
    mixed_perm (I:=J) (repeat_pair hv hb) hd.le (List.Perm.swap B V [])]
end Iris71.Geo
end
end

/- AtlasPane71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
theorem seed_other (hi : seedIdeal J = ⊥) : Nonconstant J 4 := by
  intro a h
  let q : MvPolynomial (Fin 2) Ω := MvPolynomial.X 1 - MvPolynomial.C a
  have hq : q ∈ J.comap Cut.st := by
    rw [Ideal.mem_comap]
    unfold q
    rw [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
    exact h
  rw [show J.comap Cut.st = ⊥ from independent_slots hi,Ideal.mem_bot] at hq
  have he := congrArg (MvPolynomial.aeval (R:=Ω) (![0,a+1] : Fin 2 → Ω)) hq
  simp [q] at he
theorem degree_base (hp : Parent P axis) :
    deg (P.map (generic slots Ω)) baseBox = 88024*degreeG P := by
  have hd := generic_dimension slots hp.prime (independent_slots hp.seeds)
  rw [hp.size,Fintype.card_fin] at hd
  have he : dim (P.map (generic slots Ω)) = 1 := by omega
  rw [deg,he,base_face,degreeG,mixed_seed hp.prime hp.size hp.seeds jet_good,
    List.replicate_succ,List.replicate_zero]
  ring
structure Pane where
  e : (Fin 4 ⊕ Fin 1) ≃ Fin 5
  o : (Fin 1 ⊕ Fin 1) ≃ Fin 2
  h : Aligned slots fourSlots e o
  u : System
  v : System
  m : ℕ
  pos : 0 < m
  lim : rest o limits 0 + 1 = m
  gu : Good u
  gv : Good v
  frame : paddedBox fourSlots (Generic 1) (rest o limits) =
    liftSystem (Generic 1) (generic e Ω) («Y» * v^m)
  ind : ∀ {J}, J.IsPrime → seedIdeal J = ⊥ → independent e J
  line : ∀ {J}, Line J → independent e J
  proj : ∀ {J L}, J.IsPrime → independent e J → ProperList L → dim J ≤ 1+L.length →
    mixed J (u::L) = mixed (J.map (generic e Ω)) (L.map (liftSystem (Generic 1) (generic e Ω)))
  drop : ∀ {J}, J.IsPrime → dim J = 3 → seedIdeal J = ⊥ → mixed J [v,u,v] = 0
  both : ∀ {J}, dim J = 3 → mixed J [«Y»,u,v] = mixed J [«Y»,S,T]
  pair : ∀ {J}, dim J = 2 → mixed J [u,v] = mixed J [S,T]
theorem pane_proj {e : (Fin 4 ⊕ Fin 1) ≃ Fin 5} (h : directions Ω (seedPoly e Ω) = [U])
    (hp : J.IsPrime) (hi : independent e J) (hl : ProperList L) (hd : dim J ≤ 1+L.length) :
    mixed J (U::L) = mixed (J.map (generic e Ω)) (L.map (liftSystem (Generic 1) (generic e Ω))) := by
  have he := generic_mixed e hp hi hl (by simpa using hd)
  rw [h] at he
  exact he
def firstPane : Pane where
  e := slotsS
  o := orderS
  h := alignS
  u := S
  v := T
  m := 277200
  pos := by decide
  lim := rfl
  gu := S_good
  gv := T_good
  frame := left_face
  ind := fun hp hi => independent_slotsS hp (seed_first hi)
  line := fun hp => independent_slotsS hp.prime hp.seed
  proj := pane_proj directions_slotsS
  drop := seeds_right
  both := fun _ => rfl
  pair := fun _ => rfl
def secondPane : Pane where
  e := slotsT
  o := orderT
  h := alignT
  u := T
  v := S
  m := 3612000
  pos := by decide
  lim := rfl
  gu := T_good
  gv := S_good
  frame := right_face
  ind := fun hp hi => independent_slotsT hp (seed_other hi)
  line := fun hp => independent_slotsT hp.prime hp.other
  proj := pane_proj directions_slotsT
  drop := by
    intro J hp hd hi
    rw [mixed_perm (I:=J) ((repeat_pair T_good S_good).cons S_good) hd.le
      ((List.Perm.swap S T []).cons S),seeds_left hp hd hi]
  both := fun hd => mixed_perm ((repeat_pair T_good S_good).cons jet_good) hd.le
    ((List.Perm.swap S T []).cons «Y»)
  pair := fun hd => mixed_perm (repeat_pair T_good S_good) hd.le (List.Perm.swap S T [])
end Iris71.Geo
end
end

/- IrisGeoDirectReverse -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
variable {C Z₀ : Ideal R} {A : System} {F Q N D : R} {d : ℕ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem reverse_zero (hp : Parent Z₀ false) (ha : Good A) : mixed Z₀ [T,A,T] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hs := seed_other hp.seeds
  have hm := generic_dimension slotsT hp.prime (independent_slotsT hp.prime hs)
  rw [hp.size,Fintype.card_fin] at hm
  have hj : dim (Z₀.map (generic slotsT Ω)) ≤ 2 := by omega
  have h₁ := ha.change_system (Generic 1) (generic slotsT Ω)
  have he := mixed_pow (l:=[liftSystem (Generic 1) (generic slotsT Ω) A])
    (by simpa [ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [rotate3 hp.size.le T_good ha T_good,rotate3 hp.size.le ha T_good T_good,
    mixed_slotsT hp.prime hs ((proper1 ha).cons T_good)
      (by simp [hp.size]),List.map_cons,List.map_cons,List.map_nil,T_image,he]
def reverseX (Z₀ : Ideal R) := mixed Z₀ [B₂,U,T]
def reverseY (Z₀ : Ideal R) := mixed Z₀ [B₂,B₂,T]/2-reverseX Z₀
theorem reverse_nn (hd : dim Z₀ = 3) : 0 ≤ reverseX Z₀ ∧ 0 ≤ reverseY Z₀ := by
  have hm := mixed_mono ((proper1 T_good).cons (frame_good 2 2)) hd.le
    axisU_good (frame_good 1 1) (jet_pencil (by decide : (0:Fin 5) ≤ 1))
  rw [three_swap hd axisU_good (frame_good 2 2) T_good] at hm
  exact ⟨mixed_nonneg (((proper1 T_good).cons axisU_good).cons (frame_good ..)) hd.le,
    by unfold reverseY reverseX
       linarith only [hm,jet_index ((proper1 T_good).cons (frame_good 2 2)) hd.le]⟩
theorem reverse_price (hd : dim Z₀ = 3) :
    Link.c θ*reverseY Z₀+Plane.a θ*reverseX Z₀ ≤ degreeJ Z₀ := by
  have hh := jet_mixed ((proper1 T_good).cons jet_good) hd.le
  rw [three_swap hd axisU_good jet_good T_good,three_swap hd (frame_good 2 2) jet_good T_good,
    jet_mixed ((proper1 T_good).cons axisU_good) hd.le,
    jet_mixed ((proper1 T_good).cons (frame_good 2 2)) hd.le,
    three_swap hd axisU_good (frame_good 2 2) T_good] at hh
  rw [degreeJ,hh]
  unfold Link.c Plane.a θ reverseY reverseX
  linarith only [mixed_nonneg (((proper1 T_good).cons axisU_good).cons axisU_good) hd.le]
theorem Probe.reverse (p : Probe Z₀ F Q N D) (q : PlaneLaw Z₀ F d)
    (h : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3) :
    mixed Z₀ [varied Ω Q,B₁,T] ≤ reverseY Z₀+planeX F*reverseX Z₀ := by
  have hd := h.size
  have hw := (plane_widths h.prime hd hv).2
  have hh := p.polar.estimate ((proper1 T_good).cons (frame_good 1 1)) hd.le
  rw [reverse_zero h (frame_good ..),hw,three_swap hd S_good (frame_good 1 1) T_good,q.total] at hh
  have h₁ := jet_index ((proper1 T_good).cons (frame_good 2 2)) hd.le
  rw [three_swap hd (frame_good 1 1) (frame_good 2 2) T_good] at h₁
  have h₂ := jet_index ((proper1 T_good).cons axisU_good) hd.le
  rw [three_swap hd (frame_good 1 1) axisU_good T_good,hw] at h₂
  rw [q.second] at h₂ hh
  have hx : (1:ℚ) ≤ planeX F := by exact_mod_cast p.polar.vertical.trans_le p.polar.xy
  unfold reverseY reverseX
  linarith only [hh,h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hx)]
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectProper -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
variable {C Z₀ : Ideal R} {F Q N D : R} {d : ℕ}
local notation "B₁" => frame 1 1
theorem reverse_limit (hd : dim Z₀ = 3) (hj : degreeJ Z₀ ≤ 300000)
    (hx : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000) :
    reverseY Z₀ + planeX F*reverseX Z₀ < p7000 := by
  obtain ⟨h₁,h₂⟩ := reverse_nn hd
  have h₃ := reverse_price hd
  have h₄ := (le_add_of_nonneg_right (mul_nonneg Dual.slope.ap.le h₁)).trans h₃
  have h₅ := (le_add_of_nonneg_left (mul_nonneg (Link.c_pos Dual.slope).le h₂)).trans h₃
  have h₆ := (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (planeX F))).trans hx
  norm_num [Link.c,Plane.a,θ,p7000] at h₄ h₆ ⊢
  linarith only [h₄,h₆,hj]
theorem Probe.remains (p : Probe Z₀ F Q N D) (q : PlaneLaw Z₀ F d) (hn : Q ∉ Z₀)
    (h : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3)
    (hj : degreeJ Z₀ ≤ 300000) (hx : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000)
    (hc : C.IsPrime) (hd : dim C = 2) (hs : Nonconstant C 3) (hl : Z₀ ≤ C)
    (hi : PairFull C) (he : pEquation ∈ C) : Q ∉ C := by
  obtain ⟨H,b⟩ := branch hc hd hi
  have ht := b.lower hc hd hs
    (show MvPolynomial.X 3^p7000 - MvPolynomial.X 4 ∈ C from he) (by decide)
  intro hm
  have hu := component_cut h.prime h.size hn hc hd hl hm ((proper1 T_good).cons (frame_good 1 1))
    rfl (varied_good _) (varied_var _)
  exact (reverse_limit h.size hj hx).not_ge ((ht.trans hu).trans (p.reverse q h hv))
theorem regular_choice (q : PlaneLaw Z₀ F d)
    (h : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3)
    (hj : degreeJ Z₀ ≤ 300000) (hx : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000)
    (hc : C.IsPrime) (hd : dim C = 2) (hs : Nonconstant C 3) (hl : Z₀ ≤ C)
    (hi : PairFull C) (he : pEquation ∈ C)
    (hp : 0 < planeY F → ∃ Q N D, Probe Z₀ F Q N D ∧ Q ∉ Z₀) :
    Adequate Z₀ C F := by
  intro hy
  obtain ⟨Q,N,D,p,hn⟩ := hp hy
  exact ⟨Q,N,D,p,p.remains q hn h hv hj hx hc hd hs hl hi he⟩
end Iris71.Geo.Flow
end
end

/- AtlasMarginalHigh71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable {K E L ι σ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι]
variable {A B : Submodule K L} {d e : G ι}
variable {V : ι → Submodule K L} {θ : MvPolynomial ι K →ₐ[K] E} {x y : L}
variable {κ : Type} [Fintype κ] {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List κ} {a b : ℤ}
theorem high_transfer [Infinite K] (hm : Ratios θ) (hu : Valid U)
    [Module.Finite K A] [Module.Finite K B] (h : «over» E B = «over» E A)
    (hh : High (fun d => steps l (size (pull θ L U) B) d = a)) :
    High (fun d => steps l (size (pull θ L U) A) d = a) := by
  have : ∀ i, Module.Finite K (pull θ L U i) := by
    intro i;have := (hu.1 i).2;unfold pull;infer_instance
  obtain ⟨e,c,hc,ht⟩ := pull_clear hm hu h.ge
  obtain ⟨e',c',hc',ht'⟩ := pull_clear hm hu h.le
  obtain ⟨r,hr⟩ := (hh.both (size_le hc ht l)).both (size_le hc' ht' l)
  refine ⟨r+e',fun d hd => ?_⟩
  have hd' : r ≤ d := fun i => (Nat.le_add_right _ _).trans (hd i)
  have h₀ : r ≤ d-e' := fun i => Nat.le_sub_of_add_le (hd i)
  have h₁ := (hr d hd').1.2
  have h₂ := (hr (d-e') h₀).2
  rw [(hr (d+e) (fun i => (hd' i).trans (Nat.le_add_right _ _))).1.1] at h₁
  rw [(hr (d-e') h₀).1.1,show d-e'+e' = d from funext fun i =>
    Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (hd i))] at h₂
  exact le_antisymm h₁ h₂
theorem marginal_high [Infinite K] (hm : Ratios θ) (hu : Valid U) [Module.Finite K A]
    (hb : High (fun d => steps l (fun d => col (RingHom.ker θ) (piece U d)) d = b)) :
    High (fun d => steps l (size (pull θ L U) A) d = (finrank E («over» E A):ℤ) * b) := by
  let v := Module.finBasis E («over» E A)
  let y := fun i => (v i).val
  let B := Submodule.span K (Set.range y)
  have hB : Module.Finite K B := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have hs : «over» E B = «over» E A := by
    unfold B
    rw [«over»,Submodule.span_span_of_tower]
    exact basis_span («over» E A) v
  have hy : LinearIndependent E y := v.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr
    («over» E A).injective_subtype)
  have hh : High (fun d => steps l (size (pull θ L U) B) d =
      (finrank E («over» E A):ℤ) * b) := by
    refine hb.mp (fun d hd => ?_)
    unfold B
    rw [sample_tensor hu hy,Fintype.card_fin,steps_scale,hd]
  exact high_transfer hm hu hs hh
end Atlas71.Multi
end
end

/- AtlasJump71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Finite σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
variable {D B : Submodule K (MvPolynomial σ K)}
theorem jump_rank [Infinite K] (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hl : ProperList l) (hq : dim (RingHom.ker θ) ≤ l.length)
    (B : Submodule K S) [Module.Finite K B] :
    High (fun d => moves (l.map (carry π)) (col (RingHom.ker δ))
      (sheet (carry π ∘ canon l) B d) =
      (finrank E («over» E (B.map δ.toLinearMap)):ℤ)*symbol (RingHom.ker θ) l) := by
  let U := canon l
  have hu := canon_valid hl
  obtain ⟨t,ht⟩ := list_at (W:=U) (t:=l) (fun _ h => canon_mem h)
  have hb : High (fun d => steps t (fun d => col (RingHom.ker θ) (piece U d)) d =
      symbol (RingHom.ker θ) l) := by
    rw [moves_piece,ht]
    exact symbol_fixed hu (fun _ h => canon_mem h) hq
  have he := marginal_high (A:=B.map δ.toLinearMap) hm hu hb
  rw [← carried_size h hu,moves_steps,← List.map_map,ht] at he
  exact he
def growthRank (E : Type) [Field E] [Algebra E L] (δ : S →ₐ[K] L)
    (B D : Submodule K S) :=
  finrank E («over» E ((B * D).map δ.toLinearMap)) - finrank E («over» E (B.map δ.toLinearMap))
theorem jump_eq
    (hB : Good B) (hD : Good D) (δ : S →ₐ[K] L) :
    (growthRank E δ B D : ℤ) =
    (finrank E («over» E ((B*D).map δ.toLinearMap)):ℤ) - finrank E («over» E (B.map δ.toLinearMap)) := by
  have := (hB.mul hD).2
  have he : B ≤ B*D := by
    intro x hx;simpa using Submodule.mul_mem_mul hx hD.1
  exact Int.ofNat_sub (Submodule.finrank_mono (Submodule.span_mono (Submodule.map_mono he)))
theorem rank_stage (hD : Good D) (hu : Valid U) (π : R →ₐ[K] S) :
    Valid (extend (extend (carry π ∘ U) D) (standard σ K)) := by
  have hh : ∀ i, Good (extend (extend (carry π ∘ U) D) (standard σ K) i) := by
    rintro (_|(_|i))
    · exact standard_good _ _
    · exact hD
    exact carry_good _ (hu.1 i)
  exact ⟨hh,(standard_ample σ K).inc (product_le (fun i => (hh i).1) none)⟩
def stageBox (D : Submodule K S) (m : ℕ) := D^m * standard σ K ^ m
theorem jump_high [Infinite K] (hD : Good D) (hl : ProperList l)
    (hd : dim J ≤ l.length+1) (π : R →ₐ[K] S) :
    ∃ a : ℕ, ∀ m ≥ a, High (fun d =>
      moves (D::l.map (carry π)) (col J) (sheet (carry π ∘ canon l) (stageBox D m) d) =
        symbol J (D::l.map (carry π))) := by
  let U := canon l
  let W := extend (extend (carry π ∘ U) D) (standard σ K)
  have hv : ∀ A ∈ D :: l.map (carry π), ∃ i, W i = A := by
    intro A hA
    rcases List.mem_cons.mp hA with rfl|ha
    · exact ⟨some none,rfl⟩
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi⟩ := canon_mem hB
    exact ⟨some (some i),congrArg (carry π) hi⟩
  obtain ⟨a,ha⟩ := High.uniform (symbol_fixed (rank_stage hD (canon_valid hl) π) hv
    (I:=J) (by simpa using hd))
  refine ⟨a,fun m hm => ⟨fun _ => a,fun d hd' => ?_⟩⟩
  let e : G (Option (Option (Option (Fin l.length)))) := fun o => o.elim m fun z => z.elim m d
  have he := ha e (by rintro (_|(_|i));exact hm;exact hm;exact hd' i)
  rw [piece_extend,piece_extend,mul_assoc] at he
  exact he
end Atlas71.Multi
end
end

/- AtlasIncrement71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
variable {D B : Submodule K (MvPolynomial σ K)}
variable [Infinite K]
theorem jump_calc (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hD : Good D) (hl : ProperList l) (hq : dim (RingHom.ker θ) ≤ l.length)
    (hd : dim (RingHom.ker δ) ≤ l.length+1) :
    ∃ k : ℕ, ∀ m ≥ k, mixed (RingHom.ker δ) (D::l.map (carry π)) =
      (growthRank E δ (stageBox D m) D:ℚ) * mixed (RingHom.ker θ) l := by
  obtain ⟨a,ha⟩ := jump_high hD hl hd π
  refine ⟨a,fun m hm' => ?_⟩
  let B := stageBox D m
  have hB : Good B := (hD.pow _).mul ((standard_good σ K).pow _)
  have := hB.2
  have := (hB.mul hD).2
  obtain ⟨d,h₁,h₂,h₃⟩ := ((ha m hm').both
    ((jump_rank hm h hl hq B).both (jump_rank hm h hl hq (B*D)))).use
  rw [moves_cons,sheet,mul_assoc] at h₁
  have he : symbol (RingHom.ker δ) (D::l.map (carry π)) =
      (growthRank E δ B D:ℤ) * symbol (RingHom.ker θ) l := by
    rw [←h₁,jump_eq hB hD,sub_mul,←h₂,←h₃];rfl
  rw [mixed,mixed,he,Int.cast_mul,Int.cast_natCast]
theorem jump_projection (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hd : dim (RingHom.ker δ) ≤ dim (RingHom.ker θ)+1) (hD : Good D) :
    ∃ d : ℕ, ∀ l : List (Submodule K R), ProperList l →
      dim (RingHom.ker θ) ≤ l.length →
      mixed (RingHom.ker δ) (D::l.map (carry π)) = d*mixed (RingHom.ker θ) l := by
  let I := RingHom.ker θ
  let p := List.replicate (dim I) (standard ι K)
  have hp : ProperList p := ProperList.replicate (standard_good _ _) _
  have hq : dim (RingHom.ker θ) ≤ p.length := (List.length_replicate ..).ge
  have hpos : 0 < mixed I p := deg_positive (RingHom.ker_isPrime θ).ne_top
    (standard_good _ _) (standard_ample _ _)
  obtain ⟨r,hr⟩ := jump_calc hm h hD hp hq (hd.trans (Nat.add_le_add_right hq _))
  refine ⟨growthRank E δ (stageBox D r) D,fun l hl hd' => ?_⟩
  obtain ⟨s,hs⟩ := jump_calc hm h hD hl hd' (hd.trans (Nat.add_le_add_right hd' _))
  have he := (hr (r+s) (by omega)).symm.trans (hr r le_rfl)
  rw [hs (r+s) (by omega),mul_right_cancel₀ hpos.ne' he]
theorem growth_projection (hj : J.IsPrime) (π : R →ₐ[K] S)
    (hd : dim J ≤ dim (J.comap π) + 1) (hD : Good D) :
    ∃ d : ℕ, ∀ l : List (Submodule K R), ProperList l → dim (J.comap π) ≤ l.length →
      mixed J (D::l.map (carry π)) = d*mixed (J.comap π) l := by
  let I := J.comap π
  let : I.IsPrime := hj.comap π
  let L := FractionRing (S ⧸ J)
  let E := FractionRing (R ⧸ I)
  let ψ := (geomPoint J).comp π
  have he : RingHom.ker ψ = I := congrArg (fun Q : Ideal S => Q.comap π) (ker_geomPoint J)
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
    change ψ x = u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
    rw [show u = IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    rfl
  have hh := jump_projection (geom_ratios I) h (by rw [ker_geomPoint,ker_geomPoint];exact hd) hD
  rw [ker_geomPoint,ker_geomPoint] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasPaneDegree71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
namespace Pane
variable (p : Pane)
abbrev π := generic p.e Ω
abbrev image (P : Ideal R) := P.map p.π
abbrev D := paddedBox fourSlots (Generic 1) (rest p.o limits)
abbrev jet := liftSystem (Generic 1) p.π «Y»
def β : ℚ := p.m / 88024
def I (P : Ideal R) := mixed P [«Y»,«Y»,p.u] / 88024^2
def H (P : Ideal R) := degreeG P / 2 + p.I P / (4*p.β)
def surf (P : Ideal R) := mixed P [«Y»,p.u] / 88024
def count (P : Ideal R) := mixed P [p.u]
def W : ℕ := spaceMass 4 (rest p.o limits)
theorem β_pos : 0 < p.β := div_pos (Nat.cast_pos.mpr p.pos) (by norm_num)
theorem W_expr : (p.W:ℚ) = 4*p.β*Dual.V*88024^4 := by
  rw [W,spaceMass,Fin.prod_univ_one,p.lim,β,Dual.V]
  norm_num [Nat.factorial]
  ring
theorem dimension (hp : P.IsPrime) (hi : independent p.e P) :
    dim (p.image P) + 1 = dim P := by
  rw [generic_dimension p.e hp hi,Fintype.card_fin,Nat.add_comm]
theorem center (hp : P.IsPrime) (hi : independent p.e P) :
    (p.image P).comap p.π = P := (generic_prime p.e hp hi).2
theorem prime (hp : P.IsPrime) (hi : independent p.e P) :
    (p.image P).IsPrime := (generic_prime p.e hp hi).1
theorem degree_parent (hp : Parent P axis) :
    deg (p.image P) p.D = 88024^2 * (p.I P + 2*p.β*degreeG P) := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 2 := by omega
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (repeat_pair hf hf) hp.size.le
  rw [deg,he]
  simp only [D,p.frame,List.replicate_succ,List.replicate_zero]
  simp only [List.map_cons,List.map_nil] at hh
  rw [show p.image P = P.map (generic p.e Ω) from rfl,←hh,full_seed p.gu jet_good p.gv hp.size,
    p.drop hp.prime hp.size hp.seeds,p.both hp.size,degreeG,I,β]
  ring
theorem degree_H (hp : Parent P axis) :
    deg (p.image P) p.D = 88024^2 * (4*p.β*p.H P) := by
  rw [p.degree_parent hp,H]
  have := p.β_pos
  field_simp
  ring
theorem cross_parent (hp : Parent P axis) :
    mixed (p.image P) [p.D,p.jet] = 88024^2 * (p.I P + p.β*degreeG P) := by
  have hi := p.ind hp.prime hp.seeds
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (repeat_pair hf jet_good) hp.size.le
  simp only [List.map_cons,List.map_nil] at hh
  rw [D,p.frame]
  exact hh.symm.trans (by rw [cross_seed p.gu jet_good p.gv hp.size,p.both hp.size,degreeG,I,β];ring)
theorem degree_surf (hp : Surface P) :
    deg (p.image P) p.D = 88024 * (p.surf P + p.β*surfaceN P) := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 1 := by omega
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (L:=[«Y» * p.v^p.m]) (by simpa [ProperList] using hf) hp.size.le
  rw [deg,he,D,p.frame,List.replicate_succ,List.replicate_zero]
  exact hh.symm.trans (by rw [single_seed p.gu jet_good p.gv hp.size,p.pair hp.size,surf,surfaceN,β];ring)
theorem surf_jet (hp : Surface P) : deg (p.image P) p.jet = 88024*p.surf P := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 1 := by omega
  have hh := p.proj hp.prime hi (L:=[«Y»]) (by simpa [ProperList] using jet_good) hp.size.le
  rw [deg,he,List.replicate_succ,List.replicate_zero]
  exact hh.symm.trans (by rw [mixed_perm (I:=P) (repeat_pair p.gu jet_good) hp.size.le
    (List.Perm.swap «Y» p.u []),surf];ring)
theorem degree_line (hp : Line P) : deg (p.image P) p.D = p.count P := by
  have hd := p.dimension hp.prime (p.line hp)
  rw [hp.size] at hd
  rw [deg,show dim (p.image P) = 0 by omega,List.replicate_zero]
  exact (p.proj hp.prime (p.line hp) (L:=[]) (by simp [ProperList]) hp.size.le).symm
end Pane
end Iris71.Geo
end
end
end Twice
