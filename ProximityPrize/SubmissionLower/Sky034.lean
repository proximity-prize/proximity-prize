import ProximityPrize.SubmissionLower.Sky029
import ProximityPrize.SubmissionLower.Sky027
import ProximityPrize.SubmissionLower.Sky031

set_option Elab.async true

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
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
    (hl : 0 ≤ x) (hr : x ≤ s) (hq : 0 ≤ a) :
    share B₀ k x a * u * (min u s)^2 / s ≤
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
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ s) :
    (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) * u * (min u s)^2 / s ≤ stream (endFee u s B₀) 4 (ratio d) := by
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
  rw [div_eq_mul_inv,sum_mul,sum_mul,sum_mul]
  exact sum_le_sum fun i hi => by
    rw [← div_eq_mul_inv]
    exact share_cost _ (hk _ hi) «Z» hu hs hb (hl i hi) (hr i hi) (hh i hi).nonneg
theorem Clocked.child_layer (H : Clocked N π (paddedBox e F lim) Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 4 R d)
    (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i))
      (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ s) :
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
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ s) :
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
  weight : rows.scale = (3*h*88024:ℕ)
  rank : rows.R = levelRank U h
theorem Supply.pattern_first (s : Supply g w t h U) : Pattern U h s.first := ⟨rfl,rfl,rfl⟩
theorem Supply.pattern_second (s : Supply g w t h U) (h' : 1486 ≤ h) :
    Pattern U h (s.second h') := ⟨rfl,rfl,rfl⟩
theorem Scale.factor_pos (r : Scale h a b) : 0 < factor (3*h*b) := by
  have hh : 0 < h := by have := r.low;omega
  have := r.pos
  unfold factor; positivity
theorem Scale.level (r : Scale h a b) (p : Pattern U h rows) (i : ℕ) :
    ((b*(i+1):ℕ):ℚ)/factor (3*h*b) = rows.level i := by
  rw [Iris71.Layers.level,p.weight,factor]
  have hh : 0 < h := by have := r.low;omega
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
    Focus (r.net g w t) π E lim (factor (3*h*b)) n rows := by
  refine ⟨⟨r.factor_pos,fun j _ => box_enlarge E (hc j) (by decide) (by decide) (fun _ => le_rfl)⟩,?_⟩
  intro i hi hr
  rw [p.num] at hi
  rw [p.rank] at hr ⊢
  obtain ⟨d,hd'⟩ := hd _ hi hr
  exact ⟨b*(i+1),d,Nat.mul_le_mul_left b hi,r.level p i,hd'⟩
theorem Supply.eyesS (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (generic slotsS Ω) fourSlots (rest orderS limits) (factor (3*h*b)) 4 rows :=
  r.focus p (fun j => alignS.box_le (r.box g w t j)) (fun _ hi => s.fourS r hi)
theorem Supply.eyesT (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (generic slotsT Ω) fourSlots (rest orderT limits) (factor (3*h*b)) 4 rows :=
  r.focus p (fun j => alignT.box_le (r.box g w t j)) (fun _ hi => s.fourT r hi)
theorem Supply.eyesBoth (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (generic slots Ω) threeSlots (rest orderBoth limits) (factor (3*h*b)) 3 rows :=
  r.focus p (fun j => alignBoth.box_le (r.box g w t j)) (fun _ hi => s.three r hi)
theorem sameSystem (V : System) : liftSystem Ω (AlgHom.id Ω R) V = V := by
  change Submodule.span Ω (V.map LinearMap.id : Set R) = _
  rw [Submodule.map_id,Submodule.span_eq]
theorem Supply.eyesAll (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (AlgHom.id Ω R) slots limits (factor (3*h*b)) 5 rows :=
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
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
theorem full_face : wideBox = «Y» * S^3042400 * T^262360 := by
  rw [← seedBox]
  change boxSpace slots Ω 88024 28896 _ = _
  congr 1
  funext i; fin_cases i <;> rfl
theorem left_face : leftBox = liftSystem (Generic 1) (generic slotsS Ω) («Y» * T^262360) := by
  have he : «Y» * T^262360 = boxSpace slots Ω 88024 28896 ![0,262360] := by
    rw [seedBox,pow_zero,mul_one]
  rw [he,alignS.box_eq]
  change boxSpace fourSlots (Generic 1) 88024 28896 _ = _
  congr 1;funext i;fin_cases i;rfl
theorem right_face : rightBox = liftSystem (Generic 1) (generic slotsT Ω) («Y» * S^3042400) := by
  have he : «Y» * S^3042400 = boxSpace slots Ω 88024 28896 ![3042400,0] := by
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
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
  m := 262360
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
  m := 3042400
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
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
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
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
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
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasPaneWeight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
def multiplier (axis : Bool) (E : ℚ) : ℚ := if axis then E else 1
structure ScaleEq (G C : ℕ) (E : ℚ) : Prop where
  pos : 0 < C
  large : 0 < E
  ratio : (G:ℚ) = E*C
theorem ScaleEq.fac (hs : ScaleEq G C E) : 0 < Atlas71.Physical.factor C :=
  mul_pos (Nat.cast_pos.mpr hs.pos) (by norm_num)
theorem ScaleEq.mass (hs : ScaleEq G C E) (axis : Bool) :
    multiplier axis E * (normal2 axis G C:ℚ) = E*C^2 := by
  cases axis <;> simp [multiplier,normal2,hs.ratio,pow_two,mul_assoc]
theorem ScaleEq.norm (hs : ScaleEq G C E) (axis : Bool) (m x : ℚ) :
    multiplier axis E*x/(E*Dual.V) * m / (Atlas71.Physical.factor C)^2 * normal2 axis G C =
      x * m / (Dual.V*88024^2) := by
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  calc
    _ = multiplier axis E * (normal2 axis G C:ℚ) * x * m / (E*Dual.V*(Atlas71.Physical.factor C)^2) := by ring
    _ = _ := by rw [hs.mass,Atlas71.Physical.factor];field_simp
theorem base_mass : (spaceMass 3 (rest orderBoth limits):ℚ) = Dual.V * 88024^3 := by
  norm_num [spaceMass,Dual.V,Nat.factorial]
theorem degree_jet (hs : ScaleEq G C E) (hp : Parent P axis) :
    multiplier axis E*degreeG P / (E*Dual.V) * (spaceMass 3 (rest orderBoth limits):ℚ) /
      (Atlas71.Physical.factor C)^2 * normal2 axis G C = deg (P.map (generic slots Ω)) baseBox := by
  rw [hs.norm,base_mass,degree_base hp,Dual.V]
  ring
theorem degreeG_nn (hp : Parent P axis) : 0 ≤ degreeG P :=
  div_nonneg (mixed_nonneg (seeds_proper.cons jet_good) hp.size.le) (by norm_num)
theorem mult_pos (he : 0 < E) (axis : Bool) : 0 < multiplier axis E := by
  cases axis <;> simp [multiplier,he]
namespace Pane
variable (p : Pane)
def surfQ (E : ℚ) (P : Ideal R) := (p.surf P + p.β*surfaceN P) / (4*p.β*Dual.V*E)
def lineQ (E : ℚ) (P : Ideal R) := p.count P / (4*p.β*Dual.V*E^2)
def actual (E : ℚ) (axis : Bool) (P : Ideal R) := multiplier axis E * p.H P
theorem actual_nn (he : 0 < E) (hp : Parent P axis) : 0 ≤ p.actual E axis P := by
  have hI : 0 ≤ p.I P := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good p.gu).cons jet_good) hp.size.le) (by norm_num)
  exact mul_nonneg (mult_pos he axis).le (add_nonneg (div_nonneg (degreeG_nn hp) (by norm_num))
    (div_nonneg hI (mul_pos (by norm_num) p.β_pos).le))
theorem surf_nn (hp : Surface P) : 0 ≤ p.surf P :=
  div_nonneg (mixed_nonneg (repeat_pair jet_good p.gu) hp.size.le) (by norm_num)
theorem surfQ_nn (he : 0 < E) (hp : Surface P) : 0 ≤ p.surfQ E P := by
  have hn : 0 ≤ surfaceN P := mixed_nonneg seeds_proper hp.size.le
  have := p.β_pos
  have := Dual.V_pos
  exact div_nonneg (add_nonneg (p.surf_nn hp) (mul_nonneg p.β_pos.le hn)) (by positivity)
theorem lineQ_nn (he : 0 < E) (hp : Line P) : 0 ≤ p.lineQ E P := by
  have := p.β_pos
  have := Dual.V_pos
  exact div_nonneg (mixed_nonneg (l:=[p.u]) (by simpa [ProperList] using p.gu) hp.size.le) (by positivity)
theorem weight_parent (hs : ScaleEq G C E) (hp : Parent P axis) :
    p.actual E axis P / (E*Dual.V) * p.W / (Atlas71.Physical.factor C)^2 * normal2 axis G C =
      deg (p.image P) p.D := by
  rw [actual,hs.norm,p.W_expr,p.degree_H hp,Dual.V]
  ring
theorem weight_surf (hs : ScaleEq G C E) (hp : Surface P) :
    p.surfQ E P * p.W / (Atlas71.Physical.factor C)^3 * (C*C*G:ℕ) = deg (p.image P) p.D := by
  rw [surfQ,p.W_expr,p.degree_surf hp,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  have := p.β_pos
  have := Dual.V_pos
  field_simp
theorem weight_line (hs : ScaleEq G C E) (hp : Line P) :
    p.lineQ E P * p.W / (Atlas71.Physical.factor C)^4 * (C*C*G^2:ℕ) = deg (p.image P) p.D := by
  rw [lineQ,p.W_expr,p.degree_line hp,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  have := p.β_pos
  have := Dual.V_pos
  field_simp
end Pane
end Iris71.Geo
end
end

/- AtlasTicks71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
def age (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) := (N.top P:ℚ)/unitC C
def Over (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (d : ℕ) (t : ℚ) : Prop :=
  ∀ J : Ideal R, J.IsPrime → J < P → dim J = d → t ≤ age N C J
def Early (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (z s x : ℚ) :=
  age N C P ≤ x ∧ Over N C P 4 (z+s)
def Later (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (k : ℕ) (z s b r : ℚ) :=
  age N C P ≤ baseTime z b k ∧ Over N C P 4 (z+s) ∧ Over N C P 3 (z+r) ∧ Over N C P 2 z
def Child (P : Ideal R) (k : ℕ) := (k = 0 ∧ Line P) ∨ (k = 1 ∧ Surface P)
theorem Child.prime (h : Child P k) : P.IsPrime := h.elim (fun hl => hl.2.prime) (fun hs => hs.2.prime)
theorem Child.size (h : Child P k) : dim P = k + 1 := by
  rcases h with ⟨rfl,hl⟩|⟨rfl,hs⟩
  · exact hl.size
  · exact hs.size
theorem Child.small (h : Child P k) : k ≤ 1 := by
  rcases h with ⟨rfl,hl⟩|⟨rfl,hs⟩ <;> decide
theorem Child.light (h : Child P k) : TwoLight P := h.elim (fun hl => hl.2.light) (fun hs => hs.2.light)
namespace Pane
variable (p : Pane) {M : Ideal (MvPolynomial (Fin 4) (Generic 1))}
theorem direct : Restriction p.π := restricted p.e Ω
theorem child_ind (h : Child P k) : independent p.e P :=
  h.elim (fun hl => p.line hl.2) (fun hs => p.ind hs.2.prime hs.2.seeds)
theorem shift (hm : M.IsPrime) : dim (M.comap p.π) = dim M + 1 := by
  have h := project_dimension (fraction_model Ω (Fin 1)) (generic_right p.e Ω)
    (fun i => ⟨p.e (.inl i),generic_left p.e Ω i⟩) hm (parameter_trdeg Ω (Fin 1))
  rw [Fintype.card_fin,Nat.add_comm] at h
  exact h
theorem compare (hp : P.IsPrime) (hi : independent p.e P) (hj : J.IsPrime)
    (hj' : independent p.e J) (h : p.image P ≤ p.image J) : P ≤ J := by
  have he := Ideal.comap_mono (f:=p.π) h
  rwa [p.center hp hi,p.center hj hj'] at he
theorem lift_strict (hp : P.IsPrime) (hi : independent p.e P) (h : M < p.image P) :
    M.comap p.π < P := by
  conv_rhs => rw [← p.center hp hi]
  exact lt_of_le_not_ge (Ideal.comap_mono h.le) (fun he => h.not_ge (p.direct.eq_le he))
theorem height_eq (hp : P.IsPrime) (hi : independent p.e P) :
    height N p.π (unitC C) (p.image P) = age N C P := by
  rw [height,p.center hp hi]; rfl
theorem depth_parent (hp : Parent P axis) (ht : Early N C P z s x)
    (a : ℚ) (hm : M.IsPrime) (h : M < p.image P) (hd : dim M < 4) :
    parentFloor a z s (dim M) ≤ height N p.π (unitC C) M := by
  have hl := p.lift_strict hp.prime (p.ind hp.prime hp.seeds) h
  have hh := dim_strict (hm.comap p.π) hl hp.prime.ne_top
  rw [hp.size,p.shift hm] at hh
  have he : dim M = 3 := by omega
  rw [he]
  exact ht.2 _ (hm.comap _) hl (by rw [p.shift hm,he])
theorem depth_child (hp : Child P k) (ht : Later N C P k z s b r)
    (a : ℚ) (hm : M.IsPrime) (h : M < p.image P) (hd : dim M < 4) :
    childFloor a z s r (dim M) ≤ height N p.π (unitC C) M := by
  have hl := p.lift_strict hp.prime (p.child_ind hp) h
  have hh := dim_strict (hm.comap p.π) hl hp.prime.ne_top
  rw [hp.size,p.shift hm] at hh
  have h₀ : 1 ≤ dim M := by omega
  interval_cases he : dim M
  · exact ht.2.2.2 _ (hm.comap _) hl (by rw [p.shift hm,he])
  · exact ht.2.2.1 _ (hm.comap _) hl (by rw [p.shift hm,he])
  · exact ht.2.1 _ (hm.comap _) hl (by rw [p.shift hm,he])
end Pane
end Iris71.Geo
end
end

/- AtlasPaneSites71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Pane
variable (p : Pane)
def cost (E : ℚ) (P : Ideal R) (k : ℕ) := if k = 0 then p.lineQ E P else p.surfQ E P
def scaleChild (G C k : ℕ) := C*C*G^(2-k)
theorem parent_probe (q : Weigh N G C) (hp : Parent P axis) :
    ∃ Q : Probe N p.π (p.image P) 4 (normal2 axis G C), Accounts Q 1 := by
  have hi := p.ind hp.prime hp.seeds
  apply q.parent p.direct (p.prime hp.prime hi) _ _ rfl
  · rw [p.center hp.prime hi]; exact hp
  · rw [p.center hp.prime hi]; exact p.dimension hp.prime hi
theorem child_probe (q : Weigh N G C) (hp : Child P k) :
    ∃ Q : Probe N p.π (p.image P) 4 (scaleChild G C k), Accounts Q 1 := by
  have hi := p.child_ind hp
  have hc := p.center hp.prime hi
  have h := q.two p.direct (p.prime hp.prime hi) (by rw [hc];exact hp.light)
    (by rw [hc,hp.size];have := hp.small;omega)
    (r:=1) (by rw [hc];exact p.dimension hp.prime hi) (n:=4) rfl
  rw [hc,hp.size,show 3-(k+1) = 2-k by omega] at h
  exact h
theorem child_nonneg (hs : 0 < E) (hp : Child P k) : 0 ≤ p.cost E P k := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact p.lineQ_nn hs h
  · exact p.surfQ_nn hs h
theorem weight_child (hs : ScaleEq G C E) (hp : Child P k) :
    p.cost E P k * p.W / (unitC C)^(4-k) * scaleChild G C k = deg (p.image P) p.D := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact p.weight_line hs h
  · rw [scaleChild,show 2-1=1 by decide,pow_one]
    exact p.weight_surf hs h
theorem site_parent (q : Weigh N G C) (hs : ScaleEq G C E) (hp : Parent P axis)
    (ht : Early N C P z s x) (a : ℚ) :
    Site N p.π p.D (unitC C) p.W 4 (p.image P) x (p.actual E axis P/(E*Dual.V)) 2
      (parentFloor a z s) := by
  have hi := p.ind hp.prime hp.seeds
  obtain ⟨Q,hQ⟩ := p.parent_probe q hp
  exact ⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),
    div_nonneg (p.actual_nn hs.large hp) (mul_pos hs.large Dual.V_pos).le,
    ⟨_,⟨Q⟩,(p.weight_parent hs hp).le⟩,
    (p.height_eq hp.prime hi).le.trans ht.1,fun _ => p.depth_parent hp ht a⟩
theorem site_child (q : Weigh N G C) (hs : ScaleEq G C E) (hp : Child P k)
    (ht : Later N C P k z s b r) (a : ℚ) :
    Site N p.π p.D (unitC C) p.W 4 (p.image P) (baseTime z b k) (p.cost E P k) k
      (childFloor a z s r) := by
  have hi := p.child_ind hp
  obtain ⟨Q,hQ⟩ := p.child_probe q hp
  exact ⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),p.child_nonneg hs.large hp,
    ⟨_,⟨Q⟩,(p.weight_child hs hp).le⟩,
    (p.height_eq hp.prime hi).le.trans ht.1,fun _ => p.depth_child hp ht a⟩
theorem parent_mass (q : Weigh N G C) (hp : Parent P axis) (hj : Child J k) (h : P ≤ J)
    {Q : Probe N p.π (p.image J) 4 l} (hq : Accounts Q 1) :
    (normal2 axis G C:ℚ) ≤ Q.T.mass 2 (p.image P) := by
  have hi := p.ind hp.prime hp.seeds
  have hc := p.center hp.prime hi
  have hd := Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size)
  change dim (p.image P) = 2 at hd
  have hr := hq (p.image P) (p.prime hp.prime hi) (Ideal.map_mono h)
    (by rw [hc,hd,hp.size]) (by omega)
  rw [hc,hd] at hr
  exact hr _ (q.floor hp)
end Pane
end Iris71.Geo
end
end

/- AtlasFactors71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable (E : (Fin 3 ⊕ κ) ≃ τ) {D : Submodule F (MvPolynomial τ F)}
theorem van_unit (N : Net K σ) (I : Ideal A) (hu : IsUnit f) : van N I f = 0 := by
  by_cases hp : I.IsPrime
  · exact Nat.eq_zero_of_not_pos fun hh =>
      hp.ne_top (Ideal.eq_top_of_isUnit_mem _ ((van_pos N hp hu.ne_zero).mp hh) hu)
  simp [van,hp]
theorem make_factors (N : Net K σ) (hp : Restriction π) (hD : Good D)
    (hd : dim (⊥ : Ideal B) ≤ n+1) (hf : f ≠ 0) :
    ∃ (k : ℕ) (q : ℕ → A), (∀ i < k, Prime (q i) ∧ q i ∣ f) ∧
      (∑ i ∈ range k, price E D n (π (q i))) ≤ price E D n (π f) ∧
      ∀ I, (∑ i ∈ range k, van N I (q i)) = van N I f := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ a ha =>
    exact ⟨0,fun _ => 1,by simp,by rw [sum_range_zero];exact price_nonneg E hD hd _,
      fun I => by rw [sum_range_zero,van_unit _ _ ha]⟩
  | h₃ a p ha hpr ih =>
    obtain ⟨k,q,hq,hm,hv⟩ := ih ha
    let g := Function.update q k p
    have he : g k = p := Function.update_self _ _ _
    have hl {i : ℕ} (hi : i < k) : g i = q i := Function.update_of_ne hi.ne _ _
    refine ⟨k+1,g,?_,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hu
      · rw [he];exact ⟨hpr,dvd_mul_right _ _⟩
      rw [hl hu]
      exact ⟨(hq i hu).1,(hq i hu).2.trans (dvd_mul_left _ _)⟩
    · rw [sum_range_succ,he,map_mul,add_comm]
      refine (add_le_add le_rfl (le_trans (le_of_eq ?_) hm)).trans
        (price_add E D hD hd ((map_ne_zero_iff π hp.1).mpr hpr.ne_zero)
          ((map_ne_zero_iff π hp.1).mpr ha))
      exact sum_congr rfl fun i hi => by rw [hl (mem_range.mp hi)]
    intro I
    rw [sum_range_succ,he,van_mul _ _ hpr.ne_zero ha,add_comm,← hv I]
    congr 1
    exact sum_congr rfl fun i hi => by rw [hl (mem_range.mp hi)]
theorem price_dvd (hD : Good D) (hd : dim (⊥ : Ideal B) ≤ n+1) (hx : x ≠ 0) (hy : y ∣ x) :
    price E D n y ≤ price E D n x :=
  mixed_mono (ProperList.replicate hD n) (by simpa using hd) (envelope_good E _)
    (envelope_good E _) (envelope_dvd E hy hx)
theorem Restriction.clear (hp : Restriction π) (hx : x ≠ 0) :
    ∃ (f : A) (y : B), f ≠ 0 ∧ π f = x*y ∧ π f ∣ x := by
  obtain ⟨f,g,he,hg⟩ := hp.2 x
  refine ⟨f,π g,?_,he,?_⟩
  · exact (map_ne_zero_iff π hp.1).mp (by rw [he];exact mul_ne_zero hx hg.ne_zero)
  rw [he]
  exact (mul_dvd_mul_left x (hg.dvd : π g ∣ 1)).trans (by rw [mul_one])
end Atlas71.Multi
end
end

/- AtlasLayer71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {D : Submodule F (MvPolynomial τ F)}
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable {d : ℕ → ℕ} {R v : ℚ} {lim : κ → ℕ}
def orders (N : Net K σ) (π : A →ₐ[K] B) (J' : ι → Ideal B) (C : ℕ) (f : A) (i : ι) :=
  (van N ((J' i).comap π) f:ℚ) / C
def rate (E : (Fin 3 ⊕ κ) ≃ τ) (D : Submodule F B) (n : ℕ) (D₀ : ℕ) (x : B) :=
  normalized (price E D (n+1) x) D₀
theorem LayerData.profile
    (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hd : P.dim = n+2) (h : 0 < R) : Iris71.Profile P.dim R (ratio d 1) (ratio d 2) := by
  rw [hd]
  have he := P.good
  unfold Iris71.GoodDim at he
  rcases he with he|he
  · have hn : n = 1 := by omega
    subst n
    exact p.three.profile h
  · have hn : n = 2 := by omega
    subst n
    exact p.four.profile h
structure Targets (N : Net K σ) (π : A →ₐ[K] B) (J' : ι → Ideal B)
    (U : Finset ι) (P : Iris71.Motion) (n C : ℕ) (D : Submodule F B) (D₀ : ℕ)
    (W : ι → ℚ) (m : ι → ℕ) where
  direct : Restriction π
  positive : 0 < C
  size : P.dim = n+2
  probe : ∀ i, Probe N π (J' i) (n+2) (m i)
  dim_eq : ∀ i ∈ U, dim (J' i) = n
  distinct : Set.InjOn J' U
  nonneg : ∀ i ∈ U, 0 ≤ W i
  weight : ∀ i ∈ U, charge P.E P.V D₀ C (W i) * m i ≤ deg (J' i) D
theorem layer_motion (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hh : Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
    (hr : 0 < R) (ht : t ≤ N.T) (hv : v ≤ t / ((C:ℚ)*88024))
    (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
    (hf : ∀ f : A, Prime f → (∀ x ∈ enlarge (liftSystem F π (N.V t)), π f ∣ x) →
      P.Factor U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))) :
    P.Layer ℕ U W «Z» count R v := by
  let D := paddedBox E F lim
  have hD : Good D := p.stage.good
  have hd := p.stage.dim_le
  have h₀ : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hh.positive
  have hg : 0 < P.E := lt_trans zero_lt_one P.heavy
  have hV := P.volume
  have hi : IndexTwo D n := p.second
  obtain ⟨x,hx,hdiv,hprice,S,hS,hfee⟩ := separated E (m:=14448) (D:=88024) (by decide)
    p.stage p.pos p.sub hi
  obtain ⟨g,y,hg',he,hy⟩ := hh.direct.clear hx
  obtain ⟨k,q,hq,hm,ho⟩ := make_factors E N hh.direct hD hd hg'
  refine ⟨ratio d 1,ratio d 2,p.profile hh.size hr,range k,fun _ => 1/88024,
    fun i => rate E D n (d 0) (π (q i)),fun i => orders N π J' C (q i),?_,?_,?_⟩
  · intro i h
    obtain ⟨hq₁,hq₂⟩ := hq i (mem_range.mp h)
    exact ⟨by norm_num,hf _ hq₁ (fun a ha => (map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
  · have h := hm.trans (price_dvd E hD hd hx hy)
    exact price_normal (q:=fun i => price E D (n+1) (π (q i))) h₀
      ((add_le_add h le_rfl).trans hprice)
  · have h := paid_squares hD hh.dim_eq hh.distinct hh.probe
      (fun i h => charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
    exact square_normal hg hV h₀ hc hh.nonneg
      (fun i h => cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
      (fun _ _ => le_max_left _ _) h hfee
end Atlas71.Multi
end
end

/- AtlasMoving71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {D : Submodule F (MvPolynomial τ F)}
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable {d : ℕ → ℕ} {R v : ℚ} {lim : κ → ℕ}
def Touch (N : Net K σ) (π : A →ₐ[K] B) (J : Ideal B) (C : ℕ) :=
  ∃ g ∈ J.comap π, ∃ j, N.w j = C ∧ pderiv j g ∉ J.comap π
theorem Targets.moving (p : ℕ) [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (h : Targets N π J' U P n C D (d 0) W m)
    (q : Stage D (enlarge (liftSystem F π (N.V t))) ⊥ (n+2) d) (hi : IndexTwo D n)
    (hd : Fintype.card σ = n + 2 + r)
    (hc : ∀ i ∈ U, dim ((J' i).comap π) = n+r)
    {j : σ} (hf : f ≠ 0) (hf' : pderiv j f ≠ 0) (hw : N.w j = C)
    (hy : NZ (Ideal.span {π f}) (π (pderiv j f)))
    (hx : π (pderiv j f) ∈ envelope E (π f))
    (hz : P.Y ≤ rate E D n (d 0) (π f))
    (hl : ∀ i ∈ U, orders N π J' C f i ≤ rate E D n (d 0) (π f) / P.Y ∨
      (Touch N π (J' i) C ∧ (m i:ℚ) = P.E * C * C)) :
    P.Factor U W count (orders N π J' C f) (rate E D n (d 0) (π f)) := by
  let B₀ := envelope E (π f)
  have hB : Good B₀ := envelope_good E _
  obtain ⟨S,hS,hs⟩ := pair_total q.good hB q.dim_le
    ((map_ne_zero_iff π h.direct.1).mpr hf) hy (envelope_self E _) hx
  have hm := hi _ hB
  have hv := q.dim_deg.2
  rw [deg,q.dim_deg.1] at hv
  rw [hv] at hm
  have hD : (0:ℚ) < d 0 := Nat.cast_pos.mpr (q.positive _ (Nat.zero_le _))
  have h₁ : (d 0:ℚ) * (∑ i ∈ U, copies S (J' i) * deg (J' i) D) ≤
      price E D (n+1) (π f) ^ 2 :=
    (mul_le_mul_of_nonneg_left ((copies_collect q.good h.distinct).trans hs) hD.le).trans hm
  refine Or.inr (Or.inl ⟨_,factor_normal
    (cost:=fun i => van N ((J' i).comap π) f)
    (b:=fun i => m i) (a:=fun i => copies S (J' i)) (val:=fun i => deg (J' i) D)
    (lt_trans zero_lt_one P.heavy) P.volume hD (Nat.cast_pos.mpr h.positive)
    h.weight (fun i _ => copies_nonneg _ _) h₁ hz ?_ ?_⟩)
  · intro i hq
    have ht := (h.probe i).pair h.direct (h.dim_eq _ hq) q.dim_le hS hf hf' hy
    rw [hw] at ht
    exact partial_cost ht
  · intro i hq
    rcases hl i hq with ha|⟨⟨g,hg,k,hk,hk'⟩,he⟩
    · exact Or.inl ha
    right
    have hh := light_pair (N:=N) (r:=r) p h.direct (h.probe i).prime
      (h.dim_eq i hq) q.dim_le hS hf hf' hy hg hk' (hk.trans hw.symm)
      (by rw [hc i hq,hd];omega) (by rw [hc i hq,h.dim_eq i hq])
    rw [hw] at hh
    rw [he]
    have hE := P.heavy
    refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (zero_le_one.trans hE.le) (Nat.cast_nonneg _))).trans_eq ?_
    ring
end Atlas71.Multi
end
end

/- AtlasRateJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {σ τ ι κ ν K : Type} [Field K] [Fintype σ] [Fintype τ] [Fintype κ] [Fintype ν] [Fintype ι]
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ} {e : (τ ⊕ ν) ≃ σ}
variable {j : (κ ⊕ ν) ≃ ι} {A : ι → ℕ} {D w : ℕ}
variable {f : MvPolynomial σ K}
def staticFee (E : (Fin 3 ⊕ ι) ≃ σ) (f : MvPolynomial σ K) :=
  jetArea (wt (jetF E) f) (wt (idxF E) f)
theorem Aligned.jet_wt (h : Aligned E F e j) (f : MvPolynomial σ K) :
    wt (jetF F) (generic e K f) = wt (jetF E) f := by
  rw [wt_generic]
  simp only [jetF,keep_at,h.jet]
  rfl
theorem Aligned.idx_wt (h : Aligned E F e j) (f : MvPolynomial σ K) :
    wt (idxF F) (generic e K f) = wt (idxF E) f := by
  rw [wt_generic]
  simp only [idxF,keep_at,h.jet]
  rfl
theorem Aligned.seed_wt (h : Aligned E F e j) (f : MvPolynomial σ K) (i : κ) :
    wt (seedF F i) (generic e K f) = wt (seedF E (j (.inl i))) f := by
  rw [wt_generic]
  simp only [seedF,keep_at,h.seed]
  rfl
def faceRate (F : (Fin 3 ⊕ κ) ≃ τ) (e : (τ ⊕ ν) ≃ σ) (B : κ → ℕ)
    (f : MvPolynomial σ K) :=
  rate F (paddedBox F (Param K ν) B) (Fintype.card τ - 2)
    (spaceMass (Fintype.card τ) B) (generic e K f)
variable [Infinite K]
theorem Aligned.first_rate {F : (Fin 3 ⊕ Fin 0) ≃ τ} {j : (Fin 0 ⊕ ν) ≃ ι}
    (h : Aligned E F e j) (B : Fin 0 → ℕ) (hf : f ≠ 0) :
    faceRate F e B f = staticFee E f / spaceVolume := by
  letI : Infinite (Param K ν) := Infinite.of_injective (algebraMap K (Param K ν))
    (algebraMap K _).injective
  have ht : Fintype.card τ = 3 := by rw [← Fintype.card_congr F]; simp
  rw [faceRate,rate,ht,show 3-2+1=2 by decide,
    unit3 B ((map_ne_zero_iff _ (generic_injective e K)).mpr hf),h.jet_wt,h.idx_wt]
  rfl
theorem Aligned.other_rate {F : (Fin 3 ⊕ Fin 1) ≃ τ} {j : (Fin 1 ⊕ ν) ≃ ι}
    (h : Aligned E F e j) (B : Fin 1 → ℕ) (hf : f ≠ 0) :
    faceRate F e B f = 3/4 * (staticFee E f / spaceVolume) +
      (wt (seedF E (j (.inl 0))) f:ℚ)*88024 / (4*((B 0:ℚ)+1)) := by
  letI : Infinite (Param K ν) := Infinite.of_injective (algebraMap K (Param K ν))
    (algebraMap K _).injective
  have ht : Fintype.card τ = 4 := by rw [← Fintype.card_congr F]; simp
  rw [faceRate,rate,ht,show 4-2+1=3 by decide,
    unit4 B ((map_ne_zero_iff _ (generic_injective e K)).mpr hf),h.jet_wt,h.idx_wt,h.seed_wt]
  rfl
end Atlas71.Multi
end
end

/- AtlasSmallFactor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
theorem wt_divisor {u : (Fin 5 →₀ ℕ) → ℕ} (hu : ∀ a b, u (a+b) = u a + u b)
    (hd : F ∣ H) (hn : H ≠ 0) : wt u F ≤ wt u H := by
  obtain ⟨g,rfl⟩ := hd
  unfold wt
  rw [sup_weight_mul_field u hu (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right _ _
theorem factorBox {m w : ℕ} {A₀ : Fin 2 → ℕ}
    (hd : F ∣ H) (hn : H ≠ 0) (hb : H ∈ boxSpace slots Ω m w A₀) :
    F ∈ boxSpace slots Ω m w A₀ := by
  rw [box_mem slots] at hb ⊢
  exact ⟨(wt_divisor (jetF_add slots) hd hn).trans hb.1,
    (wt_divisor (idxF_add slots) hd hn).trans hb.2.1,
    fun i => (wt_divisor (seedF_add slots i) hd hn).trans (hb.2.2 i)⟩
def SmallFactor (F : R) := F ∈ boxSpace slots Ω 88021 28892 limits
theorem small_var (h : SmallFactor F) (i : Fin 5) : degreeOf i F < p7000 := by
  obtain ⟨hx,_,hs⟩ := (box_mem slots).mp h
  have h₁ := hs 0
  have h₂ := hs 1
  rw [seed_wt] at h₁ h₂
  change degreeOf 3 F ≤ 3042399 at h₁
  change degreeOf 4 F ≤ 262359 at h₂
  apply Nat.lt_of_le_of_lt _ (show 3042399 < p7000 by decide)
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro d hd
  have he := (Finset.le_sup (f:=jetF slots) hd).trans hx
  change d 0+d 1+d 2 ≤ 88021 at he
  have hv := MvPolynomial.degreeOf_le_iff.mp h₁ d hd
  have hw := MvPolynomial.degreeOf_le_iff.mp h₂ d hd
  fin_cases i
  · change d 0 ≤ _; omega
  · change d 1 ≤ _; omega
  · change d 2 ≤ _; omega
  · exact hv
  · exact hw.trans (by decide)
theorem small_deriv (h : SmallFactor F) (hi : degreeOf i₀ F ≠ 0) : pderiv i₀ F ≠ 0 := by
  apply MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero
  rw [Ne,CharP.cast_eq_zero_iff Ω p7000]
  exact fun hd => (small_var h i₀).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd)
theorem factor_deriv (h : SmallFactor F) (hp : Prime F) : ∃ i, pderiv i F ≠ 0 := by
  by_contra! hh
  have hzero : F.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact small_deriv h (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (hh i)
  have he := MvPolynomial.vars_eq_empty_iff_eq_C.mp hzero
  have hn : F.coeff 0 ≠ 0 := fun h => hp.ne_zero (by rw [he,h,map_zero])
  apply hp.not_unit
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C
def Fixed (F : R) := degreeOf 3 F = 0 ∧ degreeOf 4 F = 0
theorem Fixed.deriv (h : Fixed F) (i : Fin 5) : Fixed (pderiv i F) :=
  ⟨Nat.eq_zero_of_le_zero ((deriv_degree 3 i F).trans h.1.le),
    Nat.eq_zero_of_le_zero ((deriv_degree 4 i F).trans h.2.le)⟩
theorem moving_deriv (q : Weigh N G C) (h : SmallFactor F) (hn : ¬ Fixed F) :
    ∃ i, pderiv i F ≠ 0 ∧ N.w i = C := by
  by_cases h₃ : degreeOf 3 F = 0
  · exact ⟨4,small_deriv h (fun h₄ => hn ⟨h₃,h₄⟩),q.second⟩
  exact ⟨3,small_deriv h h₃,q.first⟩
end Iris71.Geo
end
end

/- AtlasFixed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
local notation "BaseJet" => MvPolynomial (Fin 3) Ω
local notation "embed" => (rename (xSlot slots) : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
theorem jet_inj : Function.Injective (xSlot slots) :=
  fun _ _ he => Sum.inl.inj (slots.injective he)
theorem Fixed.of_jet (h : Fixed F) : ∃ f : BaseJet, embed f = F := by
  apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ jet_inj
  intro i hi
  have hh := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact (hh h.1).elim
  · exact (hh h.2).elim
theorem fixed_jet (f : BaseJet) : Fixed (embed f) := by
  have he (i : Fin 5) (hi : ∀ j, xSlot slots j ≠ i) : degreeOf i (embed f) = 0 := by
    by_contra hn
    obtain ⟨j,_,h⟩ := MvPolynomial.mem_vars_rename _ _
      (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn)
    exact hi j h
  exact ⟨he 3 (by intro j;fin_cases j <;> decide),he 4 (by intro j;fin_cases j <;> decide)⟩
theorem jet_axis (hp : Parent P true) : jetIdeal P = ⊥ := by
  have hd : dim (jetIdeal P) = 3 := hp.jets
  exact (prime_eq_of_dim (show (⊥ : Ideal BaseJet).IsPrime from inferInstance)
    (hp.prime.comap embed).ne_top bot_le (by rw [dim_zero_ideal,Fintype.card_fin];exact hd.ge)).symm
theorem Fixed.linked (hf : Fixed F) (h₀ : F ≠ 0) (hp : Parent P axis)
    (hm : F ∈ P) : axis = false := by
  cases axis
  · rfl
  obtain ⟨f,rfl⟩ := hf.of_jet
  have he : f ∈ jetIdeal P := hm
  rw [jet_axis hp,Ideal.mem_bot] at he
  exact False.elim (h₀ (by rw [he,map_zero]))
theorem Fixed.dvd (hf : Fixed F) (hF : Prime F) (hp : Parent P axis)
    (hm : F ∈ P) (h : Fixed H) (hh : H ∈ P) : F ∣ H := by
  obtain rfl := hf.linked hF.ne_zero hp hm
  have hd : dim (jetIdeal P) = 2 := hp.jets
  obtain ⟨g,hg,he⟩ := prime_view hp.prime jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  have hx (y : R) (hy : Fixed y) (hi : y ∈ P) : embed g ∣ y := by
    obtain ⟨f,rfl⟩ := hy.of_jet
    have hf' : f ∈ P.comap embed := hi
    rw [he,Ideal.mem_span_singleton] at hf'
    exact map_dvd embed hf'
  exact ((hF.irreducible.dvd_iff.mp (hx F hf hm)).resolve_left hg.not_isUnit).dvd.trans (hx H h hh)
theorem Fixed.bound (q : Weigh N G C) (hf : Fixed F) (hF : Prime F)
    (hs : SmallFactor F) (hp : Parent P axis) : van N P F ≤ G := by
  by_contra! ht
  have hm := (van_pos N hp.prime hF.ne_zero).mp ((Nat.zero_le _).trans_lt ht)
  obtain ⟨i,hi⟩ := factor_deriv hs hF
  have hd := (van_pos N hp.prime hi).mp
    ((Nat.sub_pos_of_lt ((q.high i).trans_lt ht)).trans_le (van_partial N hp.prime hF.ne_zero hi))
  have hu := hf.dvd hF hp hm (hf.deriv i) hd
  exact (partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hu hi)
end Iris71.Geo
end
end

/- AtlasFixedJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open MvPolynomial (support_rename_of_injective)
variable {f : MvPolynomial (Fin 3) Ω}
variable {u v : Submodule Ω (MvPolynomial (Fin 3) Ω)}
abbrev JetRing := MvPolynomial (Fin 3) Ω
abbrev fromJet : JetRing →ₐ[Ω] R := rename (xSlot slots)
abbrev jetCarry := carry fromJet
structure JetLaw (P : Ideal R) (f : JetRing) (b a : ℕ) : Prop where
  prime : Prime (fromJet f)
  equation : jetIdeal P = Ideal.span {f}
  first : ∀ u v, Good u → Good v →
    mixed P [jetCarry u,jetCarry v,S] = b * mixed (jetIdeal P) [u,v]
  second : ∀ u v, Good u → Good v →
    mixed P [jetCarry u,jetCarry v,T] = a * mixed (jetIdeal P) [u,v]
theorem JetLaw.mem {m n : ℕ} (q : JetLaw P f m n) : fromJet f ∈ P := by
  change f ∈ jetIdeal P
  rw [q.equation];exact Ideal.mem_span_singleton_self _
theorem JetLaw.test {m n : ℕ} (q : JetLaw P f m n) (hp : Parent P false)
    (h : Fixed F) : F ∈ P ↔ fromJet f ∣ F := by
  exact ⟨(fixed_jet f).dvd q.prime hp q.mem h,fun hd => P.mem_of_dvd hd q.mem⟩
theorem mixed_fibre (hp : P.IsPrime) (hd : dim P = 3) (hi : dim (jetIdeal P) = 2)
    (hU : Good U) : ∃ b : ℕ, ∀ u v, Good u → Good v →
    mixed P [jetCarry u,jetCarry v,U] = b * mixed (jetIdeal P) [u,v] := by
  obtain ⟨b,hb⟩ := growth_projection hp fromJet (by change dim P ≤ dim (jetIdeal P)+1;rw [hd,hi]) hU
  refine ⟨b,fun u v hu hv => ?_⟩
  have hl : ProperList [u,v] :=
    ((show ProperList [] by simp [ProperList]).cons hv).cons hu
  have hx := hb _ hl (show dim (jetIdeal P) ≤ 2 from hi.le)
  have h₁ : Good (jetCarry u) := carry_good fromJet hu
  have h₂ : Good (jetCarry v) := carry_good fromJet hv
  rw [mixed_perm (I:=P) ((repeat_pair h₂ hU).cons h₁) hd.le
    (((List.Perm.swap U (jetCarry v) []).cons (jetCarry u)).trans
      (List.Perm.swap U (jetCarry u) [jetCarry v]))]
  exact hx
theorem jet_law (hp : Parent P false) : ∃ f b a, JetLaw P f b a := by
  have hd : dim (jetIdeal P) = 2 := hp.jets
  obtain ⟨f,hf,he⟩ := prime_view hp.prime jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  obtain ⟨b,hb⟩ := mixed_fibre hp.prime hp.size hd S_good
  obtain ⟨a,ha⟩ := mixed_fibre hp.prime hp.size hd T_good
  exact ⟨f,b,a,hf,he,hb,ha⟩
end Iris71.Geo
end
end

/- AtlasJetCarry71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open MvPolynomial (support_rename_of_injective)
variable {f : MvPolynomial (Fin 3) Ω}
variable {u v : Submodule Ω (MvPolynomial (Fin 3) Ω)}
abbrev jetBox : Submodule Ω JetRing := paddedBox threeSlots Ω (rest orderBoth limits)
theorem jet_weight (f : JetRing) : wt (jetF slots) (fromJet f) = wt (jetF threeSlots) f := by
  rw [fromJet,wt,support_rename_of_injective jet_inj,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro a ha
  simp only [jetF,Function.comp_apply,Finsupp.mapDomain_apply_of_injective jet_inj]
  rfl
theorem jet_index_weight (f : JetRing) : wt (idxF slots) (fromJet f) = wt (idxF threeSlots) f := by
  rw [fromJet,wt,support_rename_of_injective jet_inj,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro a ha
  simp only [idxF,Function.comp_apply,Finsupp.mapDomain_apply_of_injective jet_inj]
  rfl
theorem fromJet_mem (f : JetRing) (m w : ℕ) :
    fromJet f ∈ boxSpace slots Ω m w ![0,0] ↔
    f ∈ boxSpace threeSlots Ω m w (fun _ => 0) := by
  rw [box_mem slots,box_mem threeSlots,jet_weight,jet_index_weight]
  have hx : ∀ i : Fin 2, wt (seedF slots i) (fromJet f) ≤ ![0,0] i := by
    intro i
    rw [seed_wt]
    fin_cases i
    · exact (fixed_jet f).1.le
    · exact (fixed_jet f).2.le
  simp [hx]
theorem zero_seeds (h : F ∈ boxSpace slots Ω i j ![0,0]) : Fixed F := by
  have hs := ((box_mem slots).mp h).2.2
  have h₃ := hs 0
  have h₄ := hs 1
  rw [seed_wt] at h₃ h₄
  exact ⟨Nat.eq_zero_of_le_zero h₃,Nat.eq_zero_of_le_zero h₄⟩
theorem carry_box (m w : ℕ) : jetCarry (boxSpace threeSlots Ω m w (fun _ => 0)) =
    boxSpace slots Ω m w ![0,0] := by
  ext F
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (fromJet_mem f m w).mpr hf
  intro hF
  obtain ⟨f,rfl⟩ := (zero_seeds hF).of_jet
  exact ⟨f,(fromJet_mem f m w).mp hF,rfl⟩
theorem jet_box_eq : jetCarry jetBox = «Y» := by
  rw [«Y»,← carry_box]
  congr 1
  unfold jetBox paddedBox
  congr 1
  funext i
  exact Fin.elim0 i
end Iris71.Geo
end
end

/- AtlasFixedArea71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open MvPolynomial (support_rename_of_injective)
variable {f : MvPolynomial (Fin 3) Ω}
variable {u v : Submodule Ω (MvPolynomial (Fin 3) Ω)}
variable {m : ℕ}
theorem jet_box_good : Good jetBox := padded_good ..
theorem jet_area_eq (hf : f ≠ 0) :
    mixed (Ideal.span {f}) [jetBox,jetBox] = 88024^2 * staticFee slots (fromJet f) := by
  have hs : Sharp jetBox (envelope threeSlots f) f :=
    box_sharp threeSlots (D:=88024) (m:=14448) (by decide) _ hf
  have he : price threeSlots jetBox 2 f = mixed (Ideal.span {f}) [jetBox,jetBox] := by
    unfold price mixed
    rw [hs.symbol (n:=2) (padded_ample threeSlots Ω (rest orderBoth limits)) jet_box_good (envelope_good ..) (by rw [dim_zero_ideal];decide)]
    rfl
  rw [←he,staticFee,jet_weight,jet_index_weight]
  have hu := unit3 (E:=threeSlots) (rest orderBoth limits) hf
  rw [Multi.normalized,base_mass,Dual.V,spaceVolume] at hu
  unfold jetBox
  linarith only [hu]
theorem JetLaw.degreeI_eq (q : JetLaw P f m n) :
    degreeI P = (m:ℚ) * staticFee slots (fromJet f) := by
  have hf : f ≠ 0 := fun h => q.prime.ne_zero (by rw [h,map_zero])
  have h := q.first _ _ jet_box_good jet_box_good
  rw [jet_box_eq,q.equation,jet_area_eq hf] at h
  rw [degreeI,h]
  ring
theorem JetLaw.degreeJ_eq (q : JetLaw P f m n) :
    degreeJ P = (n:ℚ) * staticFee slots (fromJet f) := by
  have hf : f ≠ 0 := fun h => q.prime.ne_zero (by rw [h,map_zero])
  have h := q.second _ _ jet_box_good jet_box_good
  rw [jet_box_eq,q.equation,jet_area_eq hf] at h
  rw [degreeJ,h]
  ring
end Iris71.Geo
end
end

/- IrisGeoDirectFixed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {C Z₀ J : Ideal R} {F : R} {d : ℕ}
local notation "v" => MvPolynomial.X
abbrev PairRing := MvPolynomial (Fin 2) Ω
abbrev fromPair : PairRing →ₐ[Ω] R := rename pairVar
theorem pair_inj : Function.Injective pairVar := by intro i j;fin_cases i <;> fin_cases j <;> decide
theorem pair_excludes (f : PairRing) (i : Fin 5) (hi : 2 ≤ i) :
    degreeOf i (fromPair f) = 0 := by
  by_contra h
  obtain ⟨j,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  subst i
  fin_cases j <;> revert hi <;> decide
theorem moving_full (q : PlaneLaw Z₀ F d) (hb : 1 ≤ planeB F) : PairFull Z₀ := by
  apply bot_unique
  intro f hf
  rw [Ideal.mem_bot]
  by_contra hn
  have h₁ := (q.test (fromPair f) (pair_excludes f 2 le_rfl)).mp hf
  have h₂ := var_dvd 4 h₁ ((map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hn)
  rw [pair_excludes f 4 (by decide)] at h₂
  exact (not_le_of_gt hb) h₂
theorem fixed_dimension (hp : C.IsPrime) (he : pEquation ∈ C) (hs : ¬ Nonconstant C 3) :
    dim (jetIdeal C) = dim C := by
  obtain ⟨c,hc⟩ := not_forall_not.mp hs
  obtain ⟨d,hd⟩ := not_forall_not.mp (graph_fourth he hs)
  let e : R →ₐ[Ω] JetRing := aeval ![v 0,v 1,v 2,MvPolynomial.C c,MvPolynomial.C d]
  let f := geomPoint C
  have hf (g : R) : g ∈ C ↔ f g = 0 := by
    rw [← RingHom.mem_ker]
    exact Iff.of_eq (congrArg (fun I => g ∈ I) (ker_geomPoint C).symm)
  have hh : (f.comp fromJet).comp e = f := by
    ext i
    unfold e
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X]
    fin_cases i
    · exact congrArg f (rename_X _ _)
    · exact congrArg f (rename_X _ _)
    · exact congrArg f (rename_X _ _)
    · rw [hf,map_sub,sub_eq_zero] at hc
      exact (congrArg f (rename_C _ _)).trans hc.symm
    rw [hf,map_sub,sub_eq_zero] at hd
    exact (congrArg f (rename_C _ _)).trans hd.symm
  have heq : (jetIdeal C).comap e = C := by
    ext g
    change fromJet (e g) ∈ C ↔ _
    rw [hf,hf]
    exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun hh g))
  have hv := dim_pullback e (hp.comap fromJet)
  rw [show (C.comap fromJet).comap e = C from heq] at hv
  exact (dim_pullback fromJet hp).antisymm hv
theorem pair_transfer (h : jetIdeal J = jetIdeal C) : J.comap fromPair = C.comap fromPair := by
  let e := rename (![0,1] : Fin 2 → Fin 3) (R:=Ω)
  have he : fromJet.comp e = fromPair := by
    ext i
    unfold e
    rw [AlgHom.comp_apply,rename_X,fromJet,rename_X,fromPair,rename_X]
    fin_cases i <;> rfl
  rw [← he]
  exact congrArg (fun I : Ideal JetRing => I.comap e) h
theorem static_drop (h : Parent Z₀ false) (h₀ : PairFull Z₀) (hp : C.IsPrime) (hl : Z₀ ≤ C)
    (hs : ¬ PairFull C) : dim (jetIdeal C) ≤ 1 := by
  have ht : jetIdeal Z₀ < jetIdeal C := by
    refine lt_of_le_of_ne (fun _ hx => hl hx) ?_
    intro he
    exact hs ((pair_transfer he).symm.trans h₀)
  have he := dim_strict (h.prime.comap fromJet) ht (hp.comap fromJet).ne_top
  change dim (jetIdeal C) < dim (jetIdeal Z₀) at he
  have hd : dim (jetIdeal Z₀) = 2 := h.jets
  omega
theorem static_slice (h : Parent Z₀ false) (h₀ : PairFull Z₀) (hp : C.IsPrime) (hl : Z₀ ≤ C)
    (hs : ¬ PairFull C) (hv : J.IsPrime) (hd : dim J = 1) (hj : C ≤ J)
    (he : pEquation ∈ J) (hs' : ¬ Nonconstant J 3) :
    C.comap fromPair = J.comap fromPair := by
  apply pair_transfer
  refine prime_eq_of_dim (hp.comap fromJet) (hv.comap fromJet).ne_top (fun _ hx => hj hx) ?_
  rw [show dim (jetIdeal J) = 1 from (fixed_dimension hv he hs').trans hd]
  exact static_drop h h₀ hp hl hs
end Iris71.Geo.Flow
end
end

/- IrisGeoStaticPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {J : Ideal R} {i : Fin 2}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
theorem pair_width (f : PairRing) : planeX (fromPair f) = f.totalDegree := by
  rw [planeX,fromPair,wt,support_rename_of_injective pair_inj,Finset.sup_image,totalDegree]
  apply Finset.sup_congr rfl
  intro m hm
  have hh : Finsupp.mapDomain pairVar m 2 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mp (pair_excludes f 2 le_rfl).le
    rw [fromPair,support_rename_of_injective pair_inj]
    exact Finset.mem_image_of_mem _ hm
  change Finsupp.mapDomain pairVar m (pairVar 0)+Finsupp.mapDomain pairVar m (pairVar 1)+
    Finsupp.mapDomain pairVar m 2 = m.degree
  rw [Finsupp.mapDomain_apply_of_injective pair_inj,Finsupp.mapDomain_apply_of_injective pair_inj,
      hh,Finsupp.degree_eq_sum,Fin.sum_univ_two,add_zero]
theorem pair_frame : carry fromPair (standard (Fin 2) Ω) ≤ B₁ := by
  rintro _ ⟨f,hf,rfl⟩
  change fromPair f ∈ B₁
  rw [frame,box_mem]
  have hh : planeX (fromPair f) ≤ 1 := by
    rw [pair_width];simpa [standard,mem_restrictTotalDegree] using hf
  refine ⟨hh,?_,?_⟩
  · apply Finset.sup_le
    intro m hm
    have hu := (Finset.le_sup (f:=jetF slots) hm).trans hh
    have hv := degreeOf_le_iff.mp (pair_excludes f 2 le_rfl).le _ hm
    change m 0+m 1+m 2 ≤ 1 at hu
    change m 1+2*m 2 ≤ 1
    omega
  intro j
  rw [seed_wt]
  fin_cases j
  · exact (pair_excludes f 3 (by decide)).le
  exact (pair_excludes f 4 (by decide)).le
theorem pair_dim (h : J.IsPrime) (hd : dim J = 1) (hv : Nonconstant J (pairVar i)) :
    dim (J.comap fromPair) = 1 := by
  have hm := (dim_pullback fromPair h).trans hd.le
  by_contra hn
  have hz : dim (J.comap fromPair) = 0 := by omega
  let T := PairRing ⧸ J.comap fromPair
  let : (J.comap fromPair).IsPrime := h.comap _
  let : Module.Finite Ω T := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hz
  let f := Ideal.Quotient.mkₐ Ω (J.comap fromPair)
  obtain ⟨a,ha⟩ := closed_const (IsIntegral.of_finite Ω (f (v i))).isAlgebraic
  have hh : v i-MvPolynomial.C a ∈ J.comap fromPair := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact ha
  apply hv a
  rwa [Ideal.mem_comap,fromPair,map_sub,rename_X,rename_C] at hh
theorem pair_equation (h : J.IsPrime) (hd : dim J = 1)
    (hv : Nonconstant J 0 ∨ Nonconstant J 1) :
    ∃ f : PairRing, fromPair f ≠ 0 ∧ f ∈ J.comap fromPair ∧
      (planeX (fromPair f):ℚ) ≤ mixed J [B₁] := by
  have hi : dim (J.comap fromPair) = 1 := by
    rcases hv with hv|hv
    · exact pair_dim (i:=0) h hd hv
    exact pair_dim (i:=1) h hd hv
  obtain ⟨f,hf,he⟩ := prime_view h pair_inj
    (show dim (J.comap fromPair)+1 = Fintype.card (Fin 2) by rw [hi];decide)
  have hh : J.comap fromPair = Ideal.span {f} := he
  have hn : f ≠ 0 := fun hz => hf.ne_zero (by simp [hz])
  refine ⟨f,hf.ne_zero,by rw [hh];exact Ideal.mem_span_singleton_self _,?_⟩
  have hu := ordinary_deg (J.comap fromPair)
  rw [deg,hi,List.replicate_succ,List.replicate_zero,hh,affineDegree_span_singleton hn] at hu
  obtain ⟨d,hp,hm⟩ := projection_degree h fromPair (hd.trans hi.symm)
  have hb := hm [standard (Fin 2) Ω] (by simpa [ProperList] using standard_good (Fin 2) Ω) (by simp [hi])
  rw [List.map_cons,List.map_nil,hh,hu] at hb
  rw [pair_width]
  apply le_trans _ (mixed_mono (by simp [ProperList]) hd.le
    (carry_good fromPair (standard_good _ _)) (frame_good ..) pair_frame)
  rw [hb]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hp)
end Iris71.Geo.Flow
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticCount71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open Koala7000.StaticDiff
abbrev T7000 : ℕ := 178402
def Cstat (k : ℕ) : ℕ :=
  max (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k))
theorem Cstat_upper {k : ℕ} (hk : k ≤ 136420) : Cstat k ≤ 546000 := by
  unfold Cstat
  apply max_le
  · omega
  have hd : 0 < T7000 - k := by unfold T7000;omega
  have hh := (Nat.div_lt_iff_lt_mul hd).mpr (show 2*k*(n7000-T7000)+(T7000-k)-1 <
      545999*(T7000-k) by unfold T7000 n7000;omega)
  omega
structure Data71 where
  overhead : ℕ
  word : I → K
structure Decode (M : Data71) (Γ : Finset K) where
  scalar : K → Polynomial K
  distinct : Set.InjOn scalar (Γ : Set K)
  degree : ∀ z ∈ Γ, (scalar z).natDegree ≤ b7000 + M.overhead
  hits : ∀ z ∈ Γ, T7000 ≤ (univ.filter fun i : I => (scalar z).eval (node i) = M.word i).card
def staticJetPoint (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL), 0]
lemma staticJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (staticJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [staticJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem curve_proper_cut_count (M : Data71) {Γ : Finset K}
    (_F : Decode M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {c : Class4} (_hc : Chamber4 c.1) {D : Poly4} (hD : HasCap4 D c) (hprop : D ∉ C)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ))
    (honD : ∀ γ ∈ Γ_C, MvPolynomial.eval (pt γ) D = 0) :
    (Γ_C.card : ℚ) ≤ curveDeg4 C c := by
  classical
  let cs : Fin 4 → Class4 := ![c, unitClass4, unitClass4, unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 1) (by simp [cs, leClass4, leCap4, unitClass4, unitCap4])
  have hdiv := divisorBound4_poly4 hcov C ∅ 0 hP (by simp) (by simpa using hdim) D
    (by simpa [cs] using hD) hprop Γ_C (fun γ => pointKer4 (pt γ)) (fun _ => 1)
    (fun a ha b hb heq => hinj (hsub ha) (hsub hb) (pointKer4_injective heq))
    (fun γ hγ => point_component4_poly4 hP hdim (honC γ hγ) hprop (honD γ hγ))
  have hsum : ∑ γ ∈ Γ_C, ((1 : ℕ) : ℚ) * mixedDeg4 cs (pointKer4 (pt γ)) ∅ = (Γ_C.card : ℚ) := by
    simp [mixedDeg4_pointKer4]
  rw [hsum] at hdiv
  simpa [cs, curveDeg4] using hdiv
def lowerJetPoint (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, 0, 0]
lemma lowerJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (lowerJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [lowerJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
lemma eval_lowerJetPoint_eq_static (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) {f : Poly4}
    (hZ : IsZFree f) (hE : ∀ m ∈ f.support, m 2 = 0) :
    MvPolynomial.eval (lowerJetPoint M F γ) f = MvPolynomial.eval (staticJetPoint M F γ) f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · change lowerJetPoint M F γ 2 ^ m 2 = staticJetPoint M F γ 2 ^ m 2
    rw [hE m hm, pow_zero, pow_zero]
  · change lowerJetPoint M F γ 3 ^ m 3 = staticJetPoint M F γ 3 ^ m 3
    rw [hZ m hm, pow_zero, pow_zero]
theorem static_curve_count_constY (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) {C : Ideal Poly4} {c : BaseField}
    (hY : MvPolynomial.X 0 - MvPolynomial.C c ∈ C)
    (pt : K → Fin 4 → BaseField)
    (hpt0 : ∀ γ ∈ Γ, pt γ 0 = algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    Γ_C.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have h1 := RingHom.mem_ker.mp (honC a ha hY)
  have h2 := RingHom.mem_ker.mp (honC b hb hY)
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h1 h2
  rw [hpt0 a (hsub ha)] at h1
  rw [hpt0 b (hsub hb)] at h2
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField (h1.trans h2.symm)
  exact F.distinct (hsub ha) (hsub hb)
    (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem static_curve_count_gen (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 931 ≤ M.overhead) (hhi : M.overhead ≤ 5349)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (pt : K → Fin 4 → BaseField)
    (hinj : Set.InjOn pt (Γ : Set K))
    (heval_eq : ∀ γ ∈ Γ, ∀ f : Poly4, IsZFree f → (h = 1 → ∀ m ∈ f.support, m 2 = 0) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (staticJetPoint M F γ) f)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) := by
  classical
  set m := M.overhead
  set k := b7000 + m
  have hkT : k < T7000 := by dsimp only [k, m, b7000, T7000]; omega
  have hkp : k < p7000 := by dsimp only [k, m, b7000, p7000]; omega
  have hk3 : 3 ≤ k := by dsimp only [k, m, b7000]; omega
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hsepCap : HasCap4 (sepH h R) (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    rcases hh with rfl | rfl
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) (hasCap4_sepH_1 hRcap)
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hRcap)
  have hsepZ : IsZFree (sepH h R) := isZFree_sepH h hRZ
  have hsepE : h = 1 → ∀ m ∈ (sepH h R).support, m 2 = 0 := fun h1 => by
    subst h1; simp only [sepH, ↓reduceIte]; exact EFree_pderiv (hRE rfl) 1
  let Γ_bad := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0
  let Γ_good := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) ≠ 0
  have hcard_split : Γ_C.card = Γ_bad.card + Γ_good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Γ_C) (p := fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0)
    simpa [Γ_bad, Γ_good] using this.symm
  have hbad_le : (Γ_bad.card : ℚ) ≤ curveDeg4 C (P, 0) :=
    curve_proper_cut_count M F hP hdim hCh hsepCap hsep_nC pt hinj
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hdeg_s : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ k := F.degree
  have hhits_s := F.hits
  have hnn : 0 ≤ curveDeg4 C (P, 0) := le_trans (by norm_num) hdeg_pos
  rcases Finset.eq_empty_or_nonempty Γ_good with hge | ⟨γ_ex, hγ_ex⟩
  · rw [hcard_split, hge, Finset.card_empty, add_zero]
    have h1C : (1 : ℚ) ≤ (Cstat k : ℚ) := by
      have : 1 ≤ Cstat k := le_trans (by omega : 1 ≤ 4 * k) (le_max_left _ _)
      exact_mod_cast this
    calc (Γ_bad.card : ℚ) ≤ 1 * curveDeg4 C (P, 0) := by simpa using hbad_le
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right h1C hnn
  · have hfib : ∀ i : I, (∃ γ ∈ Γ_good, (F.scalar γ).eval (node i) ≠ M.word i) →
        ((Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card : ℚ) ≤
          (2 * k : ℚ) * curveDeg4 C (P, 0) := by
      intro i ⟨γ0, hγ0, hmiss⟩
      let Q := taylorCut h R k (nodeL i) (algebraMap K L (M.word i))
      have hQ_cap : HasCap4 Q (scaleClass4 (2 * k) (P, 0)) :=
        hasCap4_taylorCut hCh h hh hact hRcap k hk3 _ _
      have hQZ : IsZFree Q := isZFree_taylorCut h hRZ k _ _
      have hQE : h = 1 → ∀ m ∈ Q.support, m 2 = 0 := by
        intro h1; subst h1
        have hQE_cd : ∀ r, ∀ m ∈ (clearedDeriv 1 R k r).support, m 2 = 0 := by
          intro r m hm
          have hE0 : ∀ n ∈ (MvPolynomial.X (0 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hE1 : ∀ n ∈ (MvPolynomial.X (1 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          unfold clearedDeriv at hm
          split_ifs at hm
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE0 m2 hm2]
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE1 m2 hm2]
          · exfalso; omega
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, EFree_num1 (hRE rfl) _ m2 hm2]
        intro m hm
        unfold Q taylorCut at hm
        rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
        · have hsumE : ∀ (s : Finset ℕ) (f : ℕ → Poly4),
              (∀ r ∈ s, ∀ n ∈ (f r).support, n 2 = 0) → ∀ n ∈ (∑ r ∈ s, f r).support, n 2 = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => intro n hn; simp at hn
            | insert a s ha ihs =>
              intro n hn; rw [Finset.sum_insert ha] at hn
              rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with ha' | hs'
              · exact hf a (Finset.mem_insert_self a s) n ha'
              · exact ihs (fun r hr => hf r (Finset.mem_insert_of_mem hr)) n hs'
          refine hsumE _ _ (fun r _ n hn => ?_) m h1'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          simp [hQE_cd r m2 hm2]
        · rw [MvPolynomial.support_neg] at h2'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2')
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          simp [hEpow _ m2 hm2]
      have hQ_eval : ∀ γ ∈ Γ_good,
          MvPolynomial.eval (pt γ) Q =
            MvPolynomial.eval (pt γ) (sepH h R) ^ (2 * (k - h) - 1) *
              algebraMap (Polynomial L) BaseField
                (Polynomial.C ((liftPoly (F.scalar γ)).eval (nodeL i) - algebraMap K L (M.word i))) := by
        intro γ hγ
        have hγΓ : γ ∈ Γ := hsub (Finset.mem_filter.mp hγ).1
        rw [heval_eq γ hγΓ Q hQZ hQE, heval_eq γ hγΓ (sepH h R) hsepZ hsepE]
        have hR0 : MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) R = 0 := by
          have := RingHom.mem_ker.mp (honC γ (Finset.mem_filter.mp hγ).1 hRinC)
          rw [heval_eq γ hγΓ R hRZ hRE] at this
          simpa [staticJetPoint, polyJetPoint] using this
        have hdegL : (liftPoly (F.scalar γ)).natDegree ≤ k := by
          rw [liftPoly, Polynomial.natDegree_map]; exact hdeg_s γ hγΓ
        simpa [staticJetPoint, polyJetPoint, Q] using
          eval_taylorCut h hh hRZ hRE (by omega) hkp (nodeL i) (algebraMap K L (M.word i))
            (liftPoly (F.scalar γ)) hdegL hR0
      have hQ_nC : Q ∉ C := by
        intro hQinC
        have h0 : MvPolynomial.eval (pt γ0) Q = 0 :=
          RingHom.mem_ker.mp (honC γ0 (Finset.mem_filter.mp hγ0).1 hQinC)
        rw [hQ_eval γ0 hγ0] at h0
        have hS0 : MvPolynomial.eval (pt γ0) (sepH h R) ≠ 0 :=
          (Finset.mem_filter.mp hγ0).2
        have hdiff0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hS0)
        have hC0 : Polynomial.C ((liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i)) = 0 :=
          IsFractionRing.injective (Polynomial L) BaseField (by simpa using hdiff0)
        have hsub0 : (liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i) = 0 :=
          Polynomial.C_eq_zero.mp hC0
        have hev : (liftPoly (F.scalar γ0)).eval (nodeL i) = algebraMap K L ((F.scalar γ0).eval (node i)) := by
          rw [liftPoly, nodeL, Polynomial.eval_map_apply]
        rw [hev, sub_eq_zero] at hsub0
        exact hmiss ((algebraMap K L).injective hsub0)
      have hcut := curve_proper_cut_count M F hP hdim (chamber4_scale hCh (2 * k)) hQ_cap hQ_nC
        pt hinj (Γ_C := Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i)
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
        (fun γ hγ => honC γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by
          have hγg := (Finset.mem_filter.mp hγ).1
          have hhit : (F.scalar γ).eval (node i) = M.word i := (Finset.mem_filter.mp hγ).2
          rw [hQ_eval γ hγg]
          have hev : (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i) := by
            rw [liftPoly, nodeL, Polynomial.eval_map_apply, hhit]
          rw [hev, sub_self, map_zero, map_zero, mul_zero])
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut.trans_eq (curveDeg4_scale hdim hCh (c := (P, 0)) (2 * k))
    let dNat : ℕ := ⌊(2 * k : ℚ) * curveDeg4 C (P, 0)⌋₊
    have hinc := incidence_bound hkT M.word F.scalar
      (F.distinct.mono ((Finset.filter_subset _ _).trans hsub))
      (fun γ hγ => hdeg_s γ (hsub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => hhits_s γ (hsub (Finset.mem_filter.mp hγ).1))
      dNat (fun i hi => Nat.le_floor (hfib i hi))
    have hincQ : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := by
      have h1 : (((T7000 - k) * (Γ_good.card - 1) : ℕ) : ℚ) ≤ (((n7000 - T7000) * dNat : ℕ) : ℚ) := by
        exact_mod_cast hinc
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (2 * k : ℚ)) hnn)) (Nat.cast_nonneg _))
    have hpos_g : 1 ≤ Γ_good.card := Finset.card_pos.mpr ⟨γ_ex, hγ_ex⟩
    have hTpos : (0 : ℚ) < ((T7000 - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < T7000 - k by omega)
    have hceil_le : ((2 * k * (n7000 - T7000) : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * ((T7000 - k : ℕ) : ℚ) := by
      have hnat : 2 * k * (n7000 - T7000) ≤
          (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) * (T7000 - k) := by
        have hD : 0 < T7000 - k := by omega
        have hdm := Nat.div_add_mod (2 * k * (n7000 - T7000) + (T7000 - k) - 1) (T7000 - k)
        have hmod := Nat.mod_lt (2 * k * (n7000 - T7000) + (T7000 - k) - 1) hD
        rw [Nat.mul_comm] at hdm
        omega
      exact_mod_cast hnat
    have hCstat_ge : (2 : ℚ) + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) ≤
        (Cstat k : ℚ) := by
      exact_mod_cast (le_max_right (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k)))
    have hgood_le : ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
      have hmul : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
          ((T7000 - k : ℕ) : ℚ) *
            ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0)) := by
        calc ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ)
            ≤ ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := hincQ
          _ = ((2 * k * (n7000 - T7000) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by push_cast; ring
          _ ≤ ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) *
                ((T7000 - k : ℕ) : ℚ)) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hceil_le hnn
          _ = _ := by ring
      exact le_of_mul_le_mul_left hmul hTpos
    have hcardQ : (Γ_C.card : ℚ) = (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ) := by
      have : Γ_C.card = Γ_bad.card + 1 + (Γ_good.card - 1) := by omega
      exact_mod_cast this
    rw [hcardQ]
    calc (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ)
        ≤ curveDeg4 C (P, 0) + curveDeg4 C (P, 0) +
            (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
          linarith
      _ = (2 + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ)) * curveDeg4 C (P, 0) := by
          ring
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hCstat_ge hnn
theorem static_curve_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 931 ≤ M.overhead) (hhi : M.overhead ≤ 5349)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (staticJetPoint M F γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) :=
  static_curve_count_gen M F hlo hhi hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC
    (staticJetPoint M F) (staticJetPoint_injOn M F) (fun _ _ _ _ _ => rfl) hdeg_pos hsub honC
lemma one_le_curveDeg4_of_nonconstY (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (hd : 1 ≤ P.1)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {γ : K} (hγ : γ ∈ Γ) (honC : C ≤ pointKer4 (pt γ))
    (hY : MvPolynomial.X 0 - MvPolynomial.C (pt γ 0) ∉ C) :
    1 ≤ curveDeg4 C (P, 0) := by
  have hcap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C (pt γ 0)) (P, 0) :=
    hasCap4_sub (hasCap4_mono (leClass4_mk hd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
  have hc := curve_proper_cut_count M F hP hdim hCh hcap hY pt hinj (Γ_C := {γ})
    (Finset.singleton_subset_iff.mpr hγ)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact honC)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; simp)
  simpa using hc
end
end Atlas71.Static
end

/- AtlasStaticLower71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open Koala7000.StaticDiff
theorem static_lower_irred_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 931 ≤ M.overhead) (hhi : M.overhead ≤ 5349)
    {d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p7000)
    {R : Poly4} (hirr : Irreducible R)
    (hRcap : HasCap4 R ((d, d, 0, d), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * (d : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hRE : ∀ m ∈ R.support, m 2 = 0 := fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1
  by_cases hsep0 : MvPolynomial.pderiv 1 R = 0
  ·
    have hZ0 : ∀ m ∈ R.support, m 1 = 0 := by
      intro m hm
      by_contra hne
      have hpos : 0 < m 1 := Nat.pos_of_ne_zero hne
      have hlt : m 1 < p7000 := by
        have hm_cap := hRcap m hm
        simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
        omega
      let m' := m - Finsupp.single 1 1
      have hm_eq : m' + Finsupp.single 1 1 = m := by
        ext i; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hi
        · subst hi; omega
        · omega
      have hc := congrArg (fun p : Poly4 => p.coeff m') hsep0
      rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hm_eq] at hc
      have hm'1 : (m' 1 + 1 : ℕ) = m 1 := by
        have := congrFun (congrArg DFunLike.coe hm_eq) 1
        simp at this; omega
      change R.coeff m * ((m' 1 + 1 : ℕ) : BaseField) = 0 at hc
      rw [hm'1] at hc
      rcases mul_eq_zero.mp hc with h0 | h0
      · exact MvPolynomial.mem_support_iff.mp hm h0
      · exact natCast_ne_zero_baseField hpos hlt h0
    let r : Polynomial BaseField := ∑ m ∈ R.support, Polynomial.monomial (m 0) (R.coeff m)
    have hR_eq : R = Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) r := by
      rw [R.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four, hZ0 m hm, hRE m hm, hRZ m hm, pow_zero, pow_zero, pow_zero,
        mul_one, mul_one, mul_one]
    have hr_irr : Irreducible r := by
      have hne : r ≠ 0 := fun h0 => hirr.ne_zero (by rw [hR_eq, h0, map_zero])
      let ret : Poly4 →+* Polynomial BaseField :=
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0, 0]
      have hret : ∀ p : Polynomial BaseField, ret (Polynomial.aeval (MvPolynomial.X 0) p) = p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n c => simp [ret, Polynomial.C_mul_X_pow_eq_monomial]
      refine ⟨fun hu => hirr.not_isUnit (by rw [hR_eq]; exact hu.map (Polynomial.aeval (MvPolynomial.X 0)).toRingHom),
        fun a b hab => ?_⟩
      have hmul : R = Polynomial.aeval (MvPolynomial.X 0) a * Polynomial.aeval (MvPolynomial.X 0) b := by
        rw [hR_eq, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) a)) := ha.map ret
        rwa [hret] at hu'
      · right
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) b)) := hb.map ret
        rwa [hret] at hu'
    have hcard1 : Γ_R.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have hev : ∀ γ ∈ Γ_R, r.eval (staticJetPoint M F γ 0) = 0 := by
        intro γ hγ
        have h0 := honR γ hγ
        rw [hR_eq] at h0
        have hcomp : ∀ p : Polynomial BaseField,
            MvPolynomial.eval (staticJetPoint M F γ) (Polynomial.aeval (MvPolynomial.X 0) p) =
              p.eval (staticJetPoint M F γ 0) := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [map_add, hp, hq]
          | monomial n c => simp [Polynomial.eval_monomial]
        rwa [hcomp] at h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hev a ha)
      have hlin_nu : ¬ IsUnit (Polynomial.X - Polynomial.C (staticJetPoint M F a 0)) := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_X_sub_C] at h0
        exact one_ne_zero h0
      have hq_u : IsUnit q := (hr_irr.isUnit_or_isUnit hq).resolve_left hlin_nu
      have hq_ne : q ≠ 0 := hq_u.ne_zero
      have hq_C : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_u)
      have hq0_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hq_C, h0, map_zero])
      have hb0 := hev b hb
      rw [hq, hq_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_C] at hb0
      have hab_eq : staticJetPoint M F a 0 = staticJetPoint M F b 0 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right hq0_ne)).symm
      exact staticJetPoint_injOn M F (hsub ha) (hsub hb) (by
        have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
          IsFractionRing.injective (Polynomial L) BaseField hab_eq
        have hs : F.scalar a = F.scalar b :=
          Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
        funext i; simp [staticJetPoint, hs])
    have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [k, b7000]; omega : 1 ≤ 4 * k) (le_max_left _ _)
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    have hnat : Γ_R.card ≤ Cstat k * d ^ 2 := hcard1.trans (Nat.mul_le_mul hC1 hd2)
    exact_mod_cast hnat
  ·
    let π : Poly4 →ₐ[BaseField] MvPolynomial (Fin 2) BaseField :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0, 0]
    let ι2 : MvPolynomial (Fin 2) BaseField →ₐ[BaseField] Poly4 :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
    have hπι : ∀ p : MvPolynomial (Fin 2) BaseField, π (ι2 p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]
        fin_cases i <;> simp [π, ι2]
    have hιπ_free : ∀ f : Poly4, IsZFree f → (∀ m ∈ f.support, m 2 = 0) → ι2 (π f) = f := by
      intro f hfZ hfE
      rw [f.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
        hfE m hm, hfZ m hm, pow_zero, pow_zero, mul_one, mul_one]
      simp [π, ι2]
    have hR_irr2 : Irreducible (π R) := by
      refine ⟨fun hu => hirr.not_isUnit (by rw [← hιπ_free R hRZ hRE]; exact hu.map ι2.toRingHom), fun a b hab => ?_⟩
      have hmul : R = ι2 a * ι2 b := by rw [← hιπ_free R hRZ hRE, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left; simpa [hπι] using ha.map π.toRingHom
      · right; simpa [hπι] using hb.map π.toRingHom
    let C : Ideal Poly4 := Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R}
    have hker_sub : ∀ p : Poly4, p - ι2 (π p) ∈ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq =>
        rw [map_add, map_add, show p + q - (ι2 (π p) + ι2 (π q)) = (p - ι2 (π p)) + (q - ι2 (π q)) by ring]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        have hid : p * MvPolynomial.X i - ι2 (π p) * ι2 (π (MvPolynomial.X i)) =
            (p - ι2 (π p)) * MvPolynomial.X i + ι2 (π p) * (MvPolynomial.X i - ι2 (π (MvPolynomial.X i))) := by
          ring
        rw [hid]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
        fin_cases i
        · simp [π, ι2]
        · simp [π, ι2]
        · change MvPolynomial.X 2 - ι2 (π (MvPolynomial.X 2)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inr rfl)
        · change MvPolynomial.X 3 - ι2 (π (MvPolynomial.X 3)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inl rfl)
    have hC_eq : C = (Ideal.span {π R}).comap π.toRingHom := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro f (rfl | rfl | rfl)
        · simp [π]
        · simp [π]
        · exact Ideal.subset_span rfl
      · intro f hf
        rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hf
        obtain ⟨q, hq⟩ := hf
        have hq' : π f = π R * q := hq
        have hspan_le : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ C :=
          Ideal.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
        have hιπ_mem : ι2 (π f) ∈ C := by
          rw [hq', map_mul, hιπ_free R hRZ hRE]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        have := Ideal.add_mem C (hspan_le (hker_sub f)) hιπ_mem
        rwa [sub_add_cancel] at this
    have hC_prime : C.IsPrime := by
      rw [hC_eq]
      have : (Ideal.span {π R}).IsPrime :=
        (Ideal.span_singleton_prime hR_irr2.ne_zero).mpr hR_irr2.prime
      exact Ideal.IsPrime.comap π.toRingHom
    have hsep_nC : sepH 1 R ∉ C := by
      intro hmem
      rw [hC_eq, Ideal.mem_comap, Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hq' : π (sepH 1 R) = π R * q := hq
      have hd1 : (π (sepH 1 R)).degreeOf 1 < (π R).degreeOf 1 := by
        have hEq : π (sepH 1 R) = MvPolynomial.pderiv 1 (π R) := by
          rw [show sepH 1 R = MvPolynomial.pderiv 1 R by simp [sepH]]
          rw [R.as_sum, map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmon : MvPolynomial.monomial m (R.coeff m) =
              MvPolynomial.C (R.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, hRE m hm, hRZ m hm, pow_zero, pow_zero, mul_one, mul_one, mul_assoc]
          rw [hmon]
          simp [π, Derivation.leibniz, MvPolynomial.pderiv_X]
        rw [hEq]
        have hpos1 : 0 < (π R).degreeOf 1 := by
          by_contra h0; push Not at h0
          have hz : MvPolynomial.pderiv 1 (π R) = 0 := by
            ext e; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
            have : e + Finsupp.single 1 1 ∉ (π R).support := by
              intro hmem'
              have := MvPolynomial.le_degreeOf_of_mem_support 1 hmem'
              simp at this; omega
            rw [MvPolynomial.notMem_support_iff.mp this]; simp
          rw [← hEq] at hz
          have hsepZ := isZFree_sepH 1 hRZ
          have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
            simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
          have := hιπ_free (sepH 1 R) hsepZ hsepE
          rw [hz, map_zero] at this
          exact hsep0 (by simpa [sepH] using this.symm)
        rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hpos1]
        intro e he
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
        have hne_c : (π R).coeff (e + Finsupp.single 1 1) ≠ 0 := by
          intro h0; exact he (by simp [h0])
        have hle := MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hne_c)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
        omega
      have hne_s : π (sepH 1 R) ≠ 0 := by
        intro h0
        have hsepZ := isZFree_sepH 1 hRZ
        have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
          simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
        have := hιπ_free (sepH 1 R) hsepZ hsepE
        rw [h0, map_zero] at this
        exact hsep0 (by simpa [sepH] using this.symm)
      have hq_ne : q ≠ 0 := fun h0 => hne_s (by rw [hq', h0, mul_zero])
      have hdeg_mul := MvPolynomial.degreeOf_mul_eq (n := 1) hR_irr2.ne_zero hq_ne
      rw [← hq'] at hdeg_mul
      omega
    let cs : Fin 4 → Class4 := ![((d, d, 0, d), 0), UClass4, J0Class4, ((d, d, 0, d), 0)]
    have hChD : Chamber4 (d, d, 0, d) := by unfold Chamber4; dsimp only; omega
    have hcov : CoversCoords4 cs :=
      ⟨⟨2, by simp [cs, J0Class4]⟩, ⟨2, by simp [cs, J0Class4]⟩,
       ⟨2, by simp [cs, J0Class4]⟩, ⟨1, by simp [cs, UClass4]⟩⟩
    have hP0_prime : (Ideal.span ({MvPolynomial.X 3} : Set Poly4)).IsPrime :=
      (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 3)).mpr MvPolynomial.prime_X
    have hX3_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by
        simp [MvPolynomial.X_ne_zero]))
    have hdim3 : DimLE4 (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) 3 := by
      simpa using dimLE4_after_section hX3_reg dimLE4_bot
    have hX2_nP0 : MvPolynomial.X 2 ∉ Ideal.span ({MvPolynomial.X 3} : Set Poly4) := by
      rw [Ideal.mem_span_singleton]
      intro ⟨q, hq⟩
      have := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) hq
      simp at this
    have hP1_prime : (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)).IsPrime := by
      let π32 : Poly4 →+* MvPolynomial (Fin 2) BaseField := π.toRingHom
      have heq : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) = RingHom.ker π32 := by
        apply le_antisymm
        · rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π32, π]
        · intro f hf
          have h0 : π f = 0 := RingHom.mem_ker.mp hf
          have hsub := hker_sub f
          rw [h0, map_zero, sub_zero] at hsub
          exact hsub
      rw [heq]; exact RingHom.ker_isPrime π32
    have hX2_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) (MvPolynomial.X 2)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_nP0)
    have hP1_eq : Ideal.span ({MvPolynomial.X 3} : Set Poly4) ⊔ Ideal.span {MvPolynomial.X 2} =
        Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      rw [← Ideal.span_union]; congr 1
    have hdim2 : DimLE4 (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) 2 := by
      rw [← hP1_eq]; exact dimLE4_after_section hX2_reg hdim3
    have hR_nP1 : R ∉ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro hmem
      have hker : π R = 0 := by
        have hle : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ RingHom.ker π.toRingHom := by
          rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π]
        exact RingHom.mem_ker.mp (hle hmem)
      exact hR_irr2.ne_zero hker
    have hR_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) R) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_nP1)
    have hC_sup : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ⊔ Ideal.span {R} = C := by
      dsimp only [C]; rw [← Ideal.span_union]; congr 1; ext x; simp [or_assoc, or_comm]
    have hdim1 : DimLE4 C 1 := by
      rw [← hC_sup]; exact dimLE4_after_section hR_reg hdim2
    have hdegC_le : curveDeg4 C ((d, d, 0, d), 0) ≤ (d : ℚ) ^ 2 := by
      have hstep0 := properCut4_poly4 cs ⊥ ({0, 2, 3} : Finset (Fin 4)) 1 (by decide) (by simpa using dimLE4_bot)
        (MvPolynomial.X 3) (by simpa [cs] using hasCap4_X_3) hX3_reg
      have hstep1 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3}) ({0, 3} : Finset (Fin 4)) 2 (by decide)
        (by simpa using hdim3) (MvPolynomial.X 2) (by simpa [cs, J0Class4] using hasCap4_X_2) hX2_reg
      have hstep2 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) ({0} : Finset (Fin 4)) 3 (by decide)
        (by simpa using hdim2) R (by simpa [cs] using hRcap) hR_reg
      rw [bot_sup_eq] at hstep0
      rw [hP1_eq] at hstep1
      rw [hC_sup] at hstep2
      have hbot := mixedDeg4_bot_eq_I4 cs (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
      have hfin : insert (1 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
      have hins1 : insert (2 : Fin 4) ({0, 3} : Finset (Fin 4)) = ({0, 2, 3} : Finset (Fin 4)) := by decide
      have hins2 : insert (3 : Fin 4) ({0} : Finset (Fin 4)) = ({0, 3} : Finset (Fin 4)) := by decide
      rw [hfin] at hstep0; rw [hins1] at hstep1; rw [hins2] at hstep2
      have hcur := mixedDeg4_curve_eq_curveDeg4 hdim1 (cs := cs)
        (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
        (by
          have h1 : cs 1 = UClass4 := rfl
          have h2 : cs 2 = J0Class4 := rfl
          have h3 : cs 3 = ((d, d, 0, d), 0) := rfl
          rw [h1, h2, h3]
          simp only [leClass4, leCap4, addClass4, addCap4, UClass4, J0Class4, unitClass4, unitCap4]
          omega)
      have hI4 : I4 (cs 0) (cs 1) (cs 2) (cs 3) = (d : ℤ) ^ 2 := by
        simp only [cs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, I4, UClass4, J0Class4,
          M4, M4Z, cap4Z]
        ring
      calc curveDeg4 C ((d, d, 0, d), 0)
          = mixedDeg4 cs C {0} := hcur.symm
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) {0, 3} := hstep2
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3}) {0, 2, 3} := hstep1
        _ ≤ mixedDeg4 cs ⊥ Finset.univ := hstep0
        _ = (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) := hbot
        _ = (d : ℚ) ^ 2 := by rw [hI4]; push_cast; rfl
    have honC : ∀ γ ∈ Γ_R, C ≤ pointKer4 (lowerJetPoint M F γ) := by
      intro γ hγ
      rw [show C = Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R} from rfl, Ideal.span_le]
      rintro f (rfl | rfl | rfl)
      · simp [pointKer4, RingHom.mem_ker, lowerJetPoint]
      · simp [pointKer4, RingHom.mem_ker, lowerJetPoint]
      · rw [SetLike.mem_coe, pointKer4, RingHom.mem_ker, eval_lowerJetPoint_eq_static M F γ hRZ hRE]
        exact honR γ hγ
    by_cases hconstY : ∃ c : BaseField, MvPolynomial.X 0 - MvPolynomial.C c ∈ C
    · obtain ⟨c, hc⟩ := hconstY
      have hc1 := static_curve_count_constY M F hc (lowerJetPoint M F) (fun _ _ => rfl) hsub honC
      have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [k, b7000]; omega : 1 ≤ 4 * k) (le_max_left _ _)
      have hd2 : 1 ≤ d ^ 2 := by nlinarith
      exact_mod_cast (hc1.trans (Nat.mul_le_mul hC1 hd2))
    · push Not at hconstY
      rcases Finset.eq_empty_or_nonempty Γ_R with rfl | ⟨γ0, hγ0⟩
      · simp; positivity
      · have hdeg1 := one_le_curveDeg4_of_nonconstY M F hC_prime hdim1 hChD hd1
          (lowerJetPoint M F) (lowerJetPoint_injOn M F) (hsub hγ0) (honC γ0 hγ0)
          (hconstY (lowerJetPoint M F γ0 0))
        have hcnt := static_curve_count_gen M F hlo hhi hC_prime hdim1 hChD 1 (Or.inl rfl)
          ⟨fun _ => hd1, fun h => by omega⟩ hRcap (fun _ => hRE)
          (Ideal.subset_span (by simp)) hsep_nC
          (lowerJetPoint M F) (lowerJetPoint_injOn M F)
          (fun γ _ f hfZ hfE => eval_lowerJetPoint_eq_static M F γ hfZ (hfE rfl))
          hdeg1 hsub honC
        exact hcnt.trans (mul_le_mul_of_nonneg_left hdegC_le (Nat.cast_nonneg _))
theorem static_lower_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 931 ≤ M.overhead) (hhi : M.overhead ≤ 5349)
    {d0 : ℕ} (hdp : d0 < p7000)
    {R : Poly4} (hRne : R ≠ 0) (hRcap : HasCap4 R ((d0, d0, 0, d0), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ 546000 * (d0 : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hC_le_cp : (Cstat k : ℚ) ≤ 546000 := by exact_mod_cast Cstat_upper (by unfold k b7000;omega)
  suffices hgen : ∀ (D : ℕ) (P : Poly4) (Γ_P : Finset K),
      P ≠ 0 → P.totalDegree ≤ D → D < p7000 →
      IsZFree P → (∀ m ∈ P.support, m 2 = 0) →
      Γ_P ⊆ Γ → (∀ γ ∈ Γ_P, MvPolynomial.eval (staticJetPoint M F γ) P = 0) →
      (Γ_P.card : ℚ) ≤ (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 by
    have htd_le : R.totalDegree ≤ d0 := by
      refine Finset.sup_le fun m hm => ?_
      have hm_cap := hRcap m hm
      simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
    have hres := hgen d0 R Γ_R hRne htd_le hdp (isZFree_of_hasCap4 hRcap)
      (fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1) hsub honR
    have htdQ : (R.totalDegree : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast htd_le
    calc (Γ_R.card : ℚ) ≤ (Cstat k : ℚ) * (R.totalDegree : ℚ) ^ 2 := hres
      _ ≤ (546000 : ℚ) * (d0 : ℚ) ^ 2 :=
          mul_le_mul hC_le_cp (sq_le_sq' (by linarith) htdQ) (sq_nonneg _) (by norm_num)
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro P Γ_P hPne hPtd hDp hPZ hPE hPsub honP
    by_cases htd0 : P.totalDegree = 0
    ·
      have hP_C : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc0 : P.coeff 0 ≠ 0 := fun h0 => hPne (by rw [hP_C, h0, map_zero])
      have hempty : Γ_P = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro γ hγ
        have h0 := honP γ hγ
        rw [hP_C, MvPolynomial.eval_C] at h0
        exact hc0 h0
      simp only [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · by_cases hirr : Irreducible P
      · have hPcap : HasCap4 P ((P.totalDegree, P.totalDegree, 0, P.totalDegree), 0) := by
          intro m hm
          have hdeg : m.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hdeg
          simp only [Support4Cap, Set.mem_ofPred_eq]
          have h2 := hPE m hm; have h3 := hPZ m hm
          omega
        exact static_lower_irred_count M F hlo hhi (Nat.pos_of_ne_zero htd0) (lt_of_le_of_lt hPtd hDp)
          hirr hPcap hPsub honP
      ·
        have hnu : ¬ IsUnit P := by
          intro hu
          obtain ⟨u, hu⟩ := hu
          have h1 : (P * (u⁻¹ : Poly4ˣ)).totalDegree = 0 := by
            rw [← hu, Units.mul_inv]; simp
          rw [MvPolynomial.totalDegree_mul_of_isDomain hPne (Units.ne_zero _)] at h1
          omega
        have hfac : ∃ A B : Poly4, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          rw [irreducible_iff] at hirr
          push Not at hirr
          exact hirr hnu
        obtain ⟨A, B, hAB, hAnu, hBnu⟩ := hfac
        have hAne : A ≠ 0 := fun h0 => hPne (by rw [hAB, h0, zero_mul])
        have hBne : B ≠ 0 := fun h0 => hPne (by rw [hAB, h0, mul_zero])
        have hAtd_pos : 0 < A.totalDegree := by
          by_contra h0; push Not at h0
          have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hAnu (by rw [hAC]; exact (isUnit_iff_ne_zero.mpr (fun h => hAne (by rw [hAC, h, map_zero]))).map MvPolynomial.C)
        have hBtd_pos : 0 < B.totalDegree := by
          by_contra h0; push Not at h0
          have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hBnu (by rw [hBC]; exact (isUnit_iff_ne_zero.mpr (fun h => hBne (by rw [hBC, h, map_zero]))).map MvPolynomial.C)
        have htd_add : P.totalDegree = A.totalDegree + B.totalDegree := by
          rw [hAB]; exact MvPolynomial.totalDegree_mul_of_isDomain hAne hBne
        have hdeg_add_var : ∀ i : Fin 4, (A * B).degreeOf i = A.degreeOf i + B.degreeOf i :=
          fun i => MvPolynomial.degreeOf_mul_eq hAne hBne
        have hP3 : P.degreeOf 3 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPZ n hn))
        have hP2 : P.degreeOf 2 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPE n hn))
        have hAZ : IsZFree A := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hBZ : IsZFree B := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hAE : ∀ m ∈ A.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        have hBE : ∀ m ∈ B.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        let Γ_A := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) A = 0
        let Γ_B := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) B = 0
        have hcov : Γ_P ⊆ Γ_A ∪ Γ_B := by
          intro γ hγ
          have h0 := honP γ hγ
          rw [hAB, map_mul] at h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)
        have hcard_le : Γ_P.card ≤ Γ_A.card + Γ_B.card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hA_cnt := ih A.totalDegree (by omega) A Γ_A hAne le_rfl (by omega) hAZ hAE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        have hB_cnt := ih B.totalDegree (by omega) B Γ_B hBne le_rfl (by omega) hBZ hBE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        calc (Γ_P.card : ℚ) ≤ (Γ_A.card : ℚ) + (Γ_B.card : ℚ) := by exact_mod_cast hcard_le
          _ ≤ (Cstat k : ℚ) * (A.totalDegree : ℚ) ^ 2 + (Cstat k : ℚ) * (B.totalDegree : ℚ) ^ 2 :=
              add_le_add hA_cnt hB_cnt
          _ ≤ (Cstat k : ℚ) * ((A.totalDegree : ℚ) + (B.totalDegree : ℚ)) ^ 2 := by
              have hnnC : (0 : ℚ) ≤ (Cstat k : ℚ) := Nat.cast_nonneg _
              have hnnAB : (0 : ℚ) ≤ 2 * (A.totalDegree : ℚ) * (B.totalDegree : ℚ) := by positivity
              nlinarith
          _ = (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 := by rw [htd_add]; push_cast; rfl
end
end Atlas71.Static
end

/- AtlasActive71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Motion
open Finset
open scoped Classical
variable {ι κ : Type} {I J : Finset ι} {P : Motion}
variable {w N t : ι → ℚ} {x y v R : ℚ}
def liftZero (B : Finset ι) (f : B → ℚ) (i : ι) : ℚ :=
  if h : i ∈ B then f ⟨i,h⟩ else 0
theorem liftZero_eq (f : J → ℚ) (i : J) : liftZero J f i = f i := by
  rw [liftZero,dif_pos i.property]
theorem sum_lift (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (f : ι → ℚ) : (∑ i ∈ I, w i*f i) = ∑ i ∈ J.attach, w i*f i := by
  rw [Finset.sum_attach J (fun i => w i*f i)]
  exact (sum_subset h (by intro i hi hn;rw [hw i hi hn,zero_mul])).symm
theorem Factor.inclusion {a : J → ℚ}
    (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.Factor J.attach (fun i => w i) (fun i => N i) a y) :
    P.Factor I w N (liftZero J a) y := by
  rcases ha with ⟨hy,hm⟩|⟨f,hf⟩|⟨S,hS,D,hD,h₁,h₂,h₃⟩
  · left
    refine ⟨hy,?_⟩
    intro i hi
    unfold liftZero
    split
    next hj => exact hm ⟨i,hj⟩ (mem_attach ..)
    exact le_rfl
  · right;left
    refine ⟨liftZero J f,hf.degree,?_,?_,?_⟩
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.quad ⟨i,hj⟩ (mem_attach ..)
      simp [liftZero,hj]
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.alt ⟨i,hj⟩ (mem_attach ..)
      left
      simp only [liftZero,dif_neg hj]
      exact div_nonneg (P.degree.le.trans hf.degree) P.degree.le
    rw [sum_lift h hw]
    simp only [liftZero_eq];exact hf.bezout
  right;right
  refine ⟨S.image Subtype.val,?_,D,hD,?_,h₂,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact h j.property
  · rw [sum_image (fun _ _ _ _ he => Subtype.ext he)]
    exact h₁
  rw [sum_lift h hw,sum_image (fun _ _ _ _ he => Subtype.ext he)]
  simp only [liftZero_eq];exact h₃
theorem Layer.inclusion (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.Layer κ J.attach (fun i => w i) (fun i => t i) (fun i => N i) R v) :
    P.Layer κ I w t N R v := by
  obtain ⟨r₁,r₂,hp,S,m,y,a,hf,hz,hs⟩ := ha
  refine ⟨r₁,r₂,hp,S,m,y,fun j => liftZero J (a j),
    fun j hj => ⟨(hf j hj).1,Factor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
  rw [sum_lift h hw]
  simp only [liftZero_eq]
  exact hs
end Iris71.Motion
end
end

/- AtlasLens71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
def topRate : ℚ := 88024/21672
def intrinsic (F : R) := staticFee slots F / Dual.V
theorem intrinsic_nn (F : R) : 0 ≤ intrinsic F :=
  div_nonneg (area_pos ..) Dual.V_pos.le
theorem intrinsic_dvd (hd : F ∣ H) (hn : H ≠ 0) : intrinsic F ≤ intrinsic H := by
  apply div_le_div_of_nonneg_right _ Dual.V_pos.le
  unfold staticFee
  rw [area_formula,area_formula]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wt_divisor (jetF_add slots) hd hn)) (by norm_num))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wt_divisor (idxF_add slots) hd hn)) (by norm_num))
theorem high_factor (F : R) : topRate * degreeOf 2 F ≤ intrinsic F := by
  have h₁ : degreeOf 2 F ≤ wt (jetF slots) F := by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro d hd
    exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=jetF slots) hd)
  have h₂ : 2*degreeOf 2 F ≤ wt (idxF slots) F := by
    rw [MvPolynomial.degreeOf_eq_sup]
    obtain h | h := F.support.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨d,hd,he⟩ := F.support.exists_mem_eq_sup h (fun d => d 2)
    rw [he]
    exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=idxF slots) hd)
  rw [intrinsic,staticFee,area_formula,topRate,Dual.V]
  have h₃ : (degreeOf 2 F:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast h₁
  have h₄ : 2*(degreeOf 2 F:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast h₂
  linarith only [h₃,h₄]
structure Lens (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] where
  e : (τ ⊕ ν) ≃ Fin 5
  u : (Fin 3 ⊕ ι) ≃ τ
  lim : ι → ℕ
  n : ℕ
  card : Fintype.card τ = n+2
  add : n+Fintype.card ν = 3
  coeff : ℚ
  positive : 0 < coeff
  magnitude : R → ℚ
  price : ∀ {F : R}, F ≠ 0 → faceRate u e lim F = magnitude F
  rel : ∀ F : R, coeff * intrinsic F ≤ magnitude F
  dvd : ∀ {F H : R}, F ∣ H → H ≠ 0 → magnitude F ≤ magnitude H
  primary : ∀ {P axis}, Parent P axis → independent e P
  bill : ℚ → Bool → Ideal R → ℚ
  nn : ∀ {P axis E}, 0 < E → Parent P axis → 0 ≤ bill E axis P
  degree : ∀ {P axis E G C}, ScaleEq G C E → Parent P axis →
    bill E axis P / (E*Dual.V) * (spaceMass (n+2) lim:ℚ) / (unitC C)^2 *
      normal2 axis G C = deg (P.map (generic e Ω)) (paddedBox u (Param Ω ν) lim)
def baseLens : Lens (Fin 3) (Fin 0) (Fin 2) where
  e := slots
  u := threeSlots
  lim := rest orderBoth limits
  n := 1
  card := Fintype.card_fin _
  add := by simp
  coeff := 1
  positive := zero_lt_one
  magnitude := intrinsic
  price := alignBoth.first_rate _
  rel := by intro F;rw [one_mul]
  dvd := intrinsic_dvd
  primary := fun hp => independent_slots hp.seeds
  bill := fun E axis P => multiplier axis E*degreeG P
  nn := fun he hp => mul_nonneg (mult_pos he _).le (degreeG_nn hp)
  degree := degree_jet
def Pane.rate (p : Pane) (F : R) := 3/4 * intrinsic F +
  (wt (seedF slots (p.o (.inl 0))) F:ℚ)*88024 / (4*((rest p.o limits 0:ℚ)+1))
def Pane.lens (p : Pane) : Lens (Fin 4) (Fin 1) (Fin 1) where
  e := p.e
  u := fourSlots
  lim := rest p.o limits
  n := 2
  card := Fintype.card_fin _
  add := by simp
  coeff := 3/4
  positive := by norm_num
  magnitude := p.rate
  price := p.h.other_rate _
  rel := by intro F;unfold rate;exact le_add_of_nonneg_right (by positivity)
  dvd := by
    intro F H hd hn
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (intrinsic_dvd hd hn) (by norm_num)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (wt_divisor (seedF_add slots _) hd hn)) (by norm_num)
  primary := fun hp => p.ind hp.prime hp.seeds
  bill := p.actual
  nn := p.actual_nn
  degree := p.weight_parent
end Iris71.Geo
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasLensControl71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
abbrev π := generic l₀.e Ω
abbrev image (P : Ideal R) := P.map l₀.π
abbrev D := paddedBox l₀.u Fν l₀.lim
abbrev W := spaceMass (l₀.n+2) l₀.lim
structure Compatible (Q : Motion) (E : ℚ) : Prop where
  size : Q.dim = l₀.n + 2
  heavy : Q.E = E
  volume : Q.V = Dual.V
  threshold : Q.Y ≤ l₀.coeff * topRate
  staticCost : E * Dual.V ≤ Q.C * l₀.coeff
def Screen (Q : Motion) (P : Ideal R) := ∃ F d, PlaneLaw P F d ∧ Q.Y ≤ l₀.magnitude F
theorem direct : Restriction l₀.π := restricted l₀.e Ω
theorem prime (hp : Parent P axis) : (l₀.image P).IsPrime :=
  (generic_prime l₀.e hp.prime (l₀.primary hp)).1
theorem center (hp : Parent P axis) : (l₀.image P).comap l₀.π = P :=
  (generic_prime l₀.e hp.prime (l₀.primary hp)).2
theorem dim_eq (hp : Parent P axis) : dim (l₀.image P) = l₀.n := by
  have he := generic_dimension l₀.e hp.prime (l₀.primary hp)
  rw [hp.size] at he
  have := l₀.add
  unfold image π
  omega
theorem probe (q : Weigh N G C) (hp : Parent P axis) :
    Nonempty (Probe N l₀.π (l₀.image P) (l₀.n+2) (normal2 axis G C)) := by
  have ha := l₀.add
  obtain ⟨p,_⟩ := q.parent l₀.direct (l₀.prime hp) (n:=l₀.n+2)
    (r:=Fintype.card ν) (axis:=axis) (by rw [l₀.center hp];exact hp)
    (by rw [l₀.dim_eq hp,l₀.center hp,hp.size];exact ha) (by omega)
  exact ⟨p⟩
theorem cost_nonneg (F : R) : 0 ≤ l₀.magnitude F :=
  (mul_nonneg l₀.positive.le (intrinsic_nn F)).trans (l₀.rel F)
theorem price_eq (h : F ≠ 0) :
    rate l₀.u l₀.D l₀.n l₀.W (l₀.π F) = l₀.magnitude F := by
  have he := l₀.price h
  rw [faceRate,l₀.card,Nat.add_sub_cancel] at he
  exact he
theorem charge_eq (hs : ScaleEq G C E) (hm : l₀.Compatible Q E) (hp : Parent P axis) :
    Atlas71.Multi.charge Q.E Q.V l₀.W C (l₀.bill E axis P) * normal2 axis G C = deg (l₀.image P) l₀.D := by
  rw [Atlas71.Multi.charge,hm.heavy,hm.volume]
  refine Eq.trans ?_ (l₀.degree hs hp)
  unfold Atlas71.Physical.factor
  ring
theorem floor (hm : l₀.Compatible Q E) (h : l₀.Screen Q P) (hF : F ≠ 0) (hP : F ∈ P) :
    Q.Y ≤ l₀.magnitude F ∧ Q.Y * degreeOf 2 F ≤ l₀.magnitude F := by
  have he : Q.Y * degreeOf 2 F ≤ l₀.magnitude F := calc
    _ ≤ l₀.coeff * topRate * degreeOf 2 F := mul_le_mul_of_nonneg_right hm.threshold (Nat.cast_nonneg _)
    _ ≤ l₀.coeff * intrinsic F := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (high_factor _) l₀.positive.le
    _ ≤ _ := l₀.rel F
  refine ⟨?_,he⟩
  by_cases hd : degreeOf 2 F = 0
  · obtain ⟨f,d,hf,hc⟩ := h
    exact hc.trans (l₀.dvd ((hf.test F hd).mp hP) hF)
  exact (le_mul_of_one_le_right Q.degree.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)).trans he
theorem axis_control (hm : l₀.Compatible Q E) (h : l₀.Screen Q P)
    (q : Weigh N G C) (hp : Parent P true) (hf : Prime F) (hs : SmallFactor F) :
    (van N P F:ℚ)/C ≤ l₀.magnitude F / Q.Y := by
  by_cases ht : F ∈ P
  · have hc := l₀.floor hm h hf.ne_zero ht
    obtain ⟨f,d,hf',_⟩ := h
    obtain ⟨i,hi⟩ := factor_deriv hs hf
    have hd : jetPlaces.card = dim P := by rw [hp.size];decide
    have hu := Polar.bound (p:=p7000) hp.prime (q.solves hp.prime hp.light)
      hd q.outside hf hi hf'.polar hf'.free hf'.prime.not_isUnit (small_var hs 2)
    apply le_trans (b:=((max (degreeOf 2 F) 1:ℕ):ℚ))
    · apply (div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr
      rw [mul_comm]
      exact_mod_cast hu
    rw [le_div_iff₀ Q.degree,mul_comm,Nat.cast_max,Nat.cast_one,mul_max_of_nonneg _ _ Q.degree.le,mul_one]
    exact max_le hc.2 hc.1
  rw [Nat.eq_zero_of_not_pos (mt (van_pos N hp.prime hf.ne_zero).mp ht),Nat.cast_zero,zero_div]
  exact div_nonneg (l₀.cost_nonneg _) Q.degree.le
end Lens
end Iris71.Geo
end
end

/- AtlasLensTargets71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
def Invoices (Q : Motion) (U₀ : Finset κ) (M : κ → Ideal R) (count : κ → ℚ) : Prop :=
  ∀ F : R, Prime F → Fixed F → SmallFactor F →
    staticFee slots F < Q.L → ∀ I ⊆ U₀, (∀ i ∈ I, F ∈ M i) →
    (∑ i ∈ I, count i) ≤ Q.A * staticFee slots F ^ 3
theorem targets (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i)) :
    Nonempty (Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D l₀.W
      w (fun i => normal2 (ax i) G C)) := by
  refine ⟨⟨l₀.direct,hs.pos,hm.size,fun i => (l₀.probe q (hp i)).some,fun i _ => l₀.dim_eq (hp i),?_,?_,?_⟩⟩
  · intro i hi j hj he
    exact hn hi hj ((l₀.center (hp i)).symm.trans ((congrArg (Ideal.comap l₀.π) he).trans (l₀.center (hp j))))
  · intro i hi
    rw [hw i hi];exact l₀.nn hs.large (hp i)
  intro i hi
  rw [hw i hi]
  exact (l₀.charge_eq hs hm (hp i)).le
theorem static_bound (hm : l₀.Compatible Q E) (F : R) :
    Q.E * staticFee slots F ≤ Q.C * l₀.magnitude F := by
  rw [hm.heavy]
  calc
    _ = E * Dual.V * intrinsic F := by rw [intrinsic,Dual.V];ring
    _ ≤ Q.C * l₀.coeff * intrinsic F := mul_le_mul_of_nonneg_right hm.staticCost (intrinsic_nn _)
    _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (l₀.rel _) Q.constant.le
theorem order_eq (q : Parent P axis) (F : R) :
    (van N ((l₀.image P).comap l₀.π) F:ℚ)/C = (van N P F:ℚ)/C := by rw [l₀.center q]
theorem fixed_bill (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hp : ∀ i, Parent (M i) (ax i)) (hw : ∀ i ∈ U₀, 0 ≤ w i) (hc : Invoices Q U₀ M count)
    (hf : Prime F) (hh : Fixed F) (hb : SmallFactor F) :
    Q.Factor U₀ w count (orders N l₀.π (fun i => l₀.image (M i)) C F) (l₀.magnitude F) := by
  let I := U₀.filter (fun i => F ∈ M i)
  refine Or.inr (Or.inr ⟨I,filter_subset _ _,staticFee slots F,area_pos ..,
    fun ht => hc F hf hh hb ht I (filter_subset _ _) (fun i h => (mem_filter.mp h).2),
    l₀.static_bound hm F,?_⟩)
  rw [mul_sum,show I = U₀.filter (fun i => F ∈ M i) from rfl,Finset.sum_filter]
  apply sum_le_sum
  intro i hi
  rw [Multi.orders,l₀.center (hp i)]
  split
  · rw [mul_comm Q.E]
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rw [hm.heavy,div_le_iff₀ (Nat.cast_pos.mpr hs.pos),← hs.ratio]
    exact Nat.cast_le.mpr (hh.bound q hf hb (hp i))
  next he =>
    rw [Nat.eq_zero_of_not_pos (mt (van_pos N (hp i).prime hf.ne_zero).mp he),
      Nat.cast_zero,zero_div,mul_zero]
theorem touching (q : Weigh N G C) (hp : Parent P false) : Touch N l₀.π (l₀.image P) C := by
  obtain ⟨f,hf,hd⟩ := (show OneLight P from hp.light)
  rw [Touch,l₀.center hp]
  rcases hd with hd|hd
  · exact ⟨f,hf,3,q.first,hd⟩
  · exact ⟨f,hf,4,q.second,hd⟩
end Lens
end Iris71.Geo
end
end

/- AtlasLensFactor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
theorem volume_eq (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀) :
    d₀ 0 = l₀.W := p.volume
theorem layer_ne (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀) :
    N.V j₀ ≠ ⊥ := by
  intro he
  have h : liftSystem Fν l₀.π (N.V j₀) = ⊥ := by simp [liftSystem,he]
  apply p.pos
  rw [h]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
theorem per_factor (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hp : ∀ i, Parent (M i) (ax i)) (hl : ∀ i ∈ U₀, l₀.Screen Q (M i))
    (hd : Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
      (fun i => normal2 (ax i) G C))
    (hc : Invoices Q U₀ M count) (hf : Prime F)
    (hdiv : ∀ f ∈ enlarge (liftSystem Fν l₀.π (N.V j₀)), l₀.π F ∣ f) :
    Q.Factor U₀ w count (Multi.orders N l₀.π (fun i => l₀.image (M i)) C F)
      (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)) := by
  have he : rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F) = l₀.magnitude F := by
    rw [l₀.volume_eq p];exact l₀.price_eq hf.ne_zero
  by_cases ht : ∃ i ∈ U₀, F ∈ M i
  · obtain ⟨i,hi,hh⟩ := ht
    have hu : l₀.π F ∈ l₀.image (M i) := by
      rw [← Ideal.mem_comap,l₀.center (hp i)]
      exact hh
    obtain ⟨g,hg,hg',hg''⟩ := incident_factor l₀.e (l₀.layer_ne p) hf
      (l₀.prime (hp i)).ne_top hu hdiv
    have hb : SmallFactor F := factorBox hg'' hg' (hbox hg)
    by_cases h : Fixed F
    · rw [he]
      exact l₀.fixed_bill q hs hm hp hd.nonneg hc hf h hb
    obtain ⟨j,hj,hw⟩ := moving_deriv q hb h
    have hy := incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
    have hdim : Fintype.card (Fin 5) = l₀.n + 2 + Fintype.card ν := by
      have := l₀.add;rw [Fintype.card_fin];omega
    refine hd.moving (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
      (generic_deriv l₀.e l₀.u j F) ?_ ?_
    · intro i' _
      rw [l₀.center (hp i'),(hp i').size,l₀.add]
    · rw [he]
      exact (l₀.floor hm (hl i hi) hf.ne_zero hh).1
    intro k hk
    have hpk := hp k
    cases hh' : ax k with
    | true =>
      rw [hh'] at hpk
      left
      rw [Multi.orders,l₀.center hpk,he]
      exact l₀.axis_control hm (hl k hk) q hpk hf hb
    | false =>
      rw [hh'] at hpk
      right
      refine ⟨l₀.touching q hpk,?_⟩
      simp [normal2,hs.ratio,hm.heavy]
  push Not at ht
  left
  rw [he]
  refine ⟨l₀.cost_nonneg _,?_⟩
  intro i hi
  rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
    (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
end Lens
end Iris71.Geo
end
end

/- AtlasLensSource71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
theorem layer (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q (M i)) (hc : Invoices Q U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.Layer ℕ U₀ w t count x (j₀ / unitC C) := by
  have h := l₀.targets q hs hm hn hp hw
  rw [←l₀.volume_eq p] at h
  exact layer_motion p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    (fun _ => l₀.per_factor q hs hm p hbox hp hl h.some hc)
theorem Invoices.lift (hc : Invoices Q U₀ M count) {I : Finset κ} (hi : I ⊆ U₀) :
    Invoices Q I.attach (fun j => M j) (fun j => count j) := by
  intro F hf hh hb hl S hS hs
  have h := hc F hf hh hb hl (S.image Subtype.val)
    (by intro i h;obtain ⟨k,_,rfl⟩ := mem_image.mp h;exact hi k.property)
    (by intro i h;obtain ⟨k,hk,rfl⟩ := mem_image.mp h;exact hs k hk)
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)] at h
  exact h
theorem source (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hF : Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) rows)
    (hbox : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hw : ∀ i ∈ U₀, 0 ≤ w i) (ht : ∀ i ∈ U₀, 0 ≤ t i)
    (hprice : ∀ i ∈ U₀, Q.f * w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) : Q.Source ℕ rows U₀ w t count := by
  refine ⟨hw,ht,hprice,?_⟩
  intro I hI _ i hi hR
  obtain ⟨j,d,hj,he,hd⟩ := hF.layer i hi hR
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  rw [←he]
  apply Motion.Layer.inclusion hj' (fun k hk hn => by
    by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
  exact l₀.layer (M:=fun k : J => M k) (ax:=fun k => ax k) q hs hm hd hj hR (hbox j)
    (fun k _ i _ h => Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
    (fun k => (hp' k).1) (fun k _ => (hp' k).2.1) (fun k _ => (hp' k).2.2.1)
    (hc.lift hU) (fun k _ => (hp' k).2.2.2)
end Lens
end Iris71.Geo
end
end

/- AtlasPaneSum71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Pane
variable (p : Pane)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def payment (E b r : ℚ) (P : Ideal R) (k : ℕ) := share b k r (p.cost E P k)
theorem pay_nn (hs : 0 < E) (hb : 0 ≤ b) (hr : 0 ≤ r) (hp : Child P k) :
    0 ≤ p.payment E b r P k := by
  have := p.child_nonneg hs hp
  unfold payment share
  split <;> positivity
theorem coarse (q : Weigh N G C) (hs : ScaleEq G C E) (hz : 0 ≤ z) (hs' : 0 < s)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (f i))
    (ht : ∀ i ∈ U₀, Early N C (M i) z s (t i)) (hl : ∀ i ∈ U₀, z ≤ t i) :
    CoarseSource rows z s (E*Dual.V) U₀ (fun i => p.actual E (f i) (M i)) t := by
  refine hF.coarse (L:=fun i => p.image (M i)) hs' hz (mul_pos hs.large Dual.V_pos) ?_
    (fun i hi => p.site_parent q hs (hp i hi) (ht i hi)) hl
  intro i hi j hj h
  have h₁ := hp i hi
  have h₂ := hp j hj
  have h₃ := p.compare h₁.prime (p.ind h₁.prime h₁.seeds) h₂.prime (p.ind h₂.prime h₂.seeds) h
  exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw [h₁.size,h₂.size]))
theorem child_compare (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i)) :
    ∀ i ∈ U₀, ∀ j ∈ U₀, p.image (M i) ≤ p.image (M j) → i = j := by
  intro i hi j hj h
  exact hn i hi j hj (p.compare (hp i hi).prime (p.child_ind (hp i hi)) (hp j hj).prime
    (p.child_ind (hp j hj)) h)
theorem pressure (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 < s) (hb : 0 ≤ b)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b (t i))
    (hl : ∀ i ∈ U₀, 0 ≤ t i) (hr : ∀ i ∈ U₀, t i ≤ s) :
    Pressure rows z s b (∑ i ∈ U₀, p.payment E b (t i) (M i) (d₀ i)) :=
  hF.pressure (L:=fun i => p.image (M i)) (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀)
    hs' hb (p.child_compare hn hp) (fun i hi => p.site_child q hs (hp i hi) (ht i hi))
    (fun i hi => (hp i hi).small) hl hr
end Pane
end Iris71.Geo
end
end
end
