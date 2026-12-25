-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky100

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzAxis -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Spot (e : ℕ) := Fin 5 × Fin (e+1)
variable {e : ℕ}
section Algebra
variable {R : Type} [CommRing R]
def jets (u v : R) : Fin 5 → R := ![1,u,u^2,v,u*v]
def entry (e : ℕ) (u v z : R) (i : Spot e) := z^(i.2 : ℕ) * jets u v i.1
def coef (P : Spot e → R) (z : R) (i : Fin 5) := ∑ k : Fin (e+1), P (i,k) * z^(k:ℕ)
def value5 (P : Spot e → R) (u v z : R) :=
  coef P z 0 + coef P z 1 * u + coef P z 2 * u^2 + coef P z 3 * v + coef P z 4 * (u*v)
theorem entry_eq (P : Spot e → R) (u v z : R) :
    ∑ i, P i * entry e u v z i = value5 P u v z := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin 5) :
      (∑ k, P (i,k) * entry e u v z (i,k)) = coef P z i * jets u v i := by
    simp only [entry,coef,sum_mul,mul_assoc]
  simp_rw [h]
  rw [Fin.sum_univ_five]
  change coef P z 0 * 1 + _ + _ + _ + _ = _
  rw [mul_one]
  rfl
theorem entry_map {S : Type} [CommRing S] (j : R →+* S) (u v z : R) (i : Spot e) :
    j (entry e u v z i) = entry e (j u) (j v) (j z) i := by
  have h (a : Fin 5) : j (jets u v a) = jets (j u) (j v) a := by
    fin_cases a <;> simp [jets]
  rw [entry,entry,map_mul,map_pow,h]
def center (P : Spot e → R) (y : R) (i : Spot e) :=
  ![P (0,i.2) + P (1,i.2)*y + P (2,i.2)*y^2,
    P (1,i.2) + 2*P (2,i.2)*y, P (2,i.2), P (3,i.2) + P (4,i.2)*y,P (4,i.2)] i.1
theorem center_ne {P : Spot e → R} (hn : P ≠ 0) (y : R) : center P y ≠ 0 := by
  intro hz
  apply hn
  funext i
  obtain ⟨a,k⟩ := i
  have h₂ : P (2,k) = 0 := congrFun hz (2,k)
  have h₄ : P (4,k) = 0 := congrFun hz (4,k)
  have h₁ : P (1,k) + 2*P (2,k)*y = 0 := congrFun hz (1,k)
  have h₃ : P (3,k) + P (4,k)*y = 0 := congrFun hz (3,k)
  simp only [h₂,h₄,mul_zero,zero_mul,add_zero] at h₁ h₃
  have h₀ : P (0,k) + P (1,k)*y + P (2,k)*y^2 = 0 := congrFun hz (0,k)
  simp only [h₁,h₂,zero_mul,add_zero] at h₀
  fin_cases a
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
theorem center_eq (P : Spot e → R) (y u v z : R) :
    value5 (center P y) (u-y) v z = value5 P u v z := by
  have h₀ : coef (center P y) z 0 = coef P z 0 + coef P z 1*y + coef P z 2*y^2 := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (0,i) + P (1,i)*y + P (2,i)*y^2) * z^(i:ℕ) = _
    ring
  have h₁ : coef (center P y) z 1 = coef P z 1 + 2*coef P z 2*y := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (1,i) + 2*P (2,i)*y) * z^(i:ℕ) = _
    ring
  have h₃ : coef (center P y) z 3 = coef P z 3 + coef P z 4*y := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (3,i) + P (4,i)*y) * z^(i:ℕ) = _
    ring
  have h₂ : coef (center P y) z 2 = coef P z 2 := rfl
  have h₄ : coef (center P y) z 4 = coef P z 4 := rfl
  rw [value5,value5,h₀,h₁,h₂,h₃,h₄]
  ring
end Algebra
theorem produce_primitive {κ : Type} (x y : L)
    (f : κ → Polynomial L) (a : κ → L) (P : Spot e → XField)
    (hn : P ≠ 0) (h : ∀ z, value5 P
      (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0) :
    ∃ Q : Spot e → Polynomial L, (∃ i, (Q i).eval x ≠ 0) ∧
    ∀ z, value5 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0 := by
  let M (z : κ) := entry e (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z))
  let P' := center P (RatFunc.C y)
  have hv (z : κ) : ∑ j, P' j * algebraMap (Polynomial L) XField (M z j) = 0 := by
    simp only [M,P',entry_map,map_sub,RatFunc.algebraMap_C]
    rw [entry_eq,center_eq]
    exact h z
  obtain ⟨Q,hQ,hw⟩ := normalize M x P' (center_ne hn _) hv
  refine ⟨Q,hQ,fun z => ?_⟩
  rw [← entry_eq]
  exact hw z
end Sheet
end Quartz71
end
end

/- QuartzCast -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
def jetsPair : Fin 5 → ℕ × ℕ := ![(0,0),(1,0),(2,0),(0,1),(1,1)]
def jetsSmall : Finset (ℕ × ℕ) := {(0,0),(1,0),(2,0),(0,1),(1,1)}
variable {e : ℕ} {H : Law}
theorem jetsSmall_index (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1) :
    ∀ d ∈ H.support, jetIndex d ∈ jetsSmall := by
  intro d hd
  have h₀ := (jet_index hd).trans hx
  have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv
  simp only [jetsSmall,jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
  omega
theorem jetsSmall_exists (d : ℕ × ℕ) (hd : d ∈ jetsSmall) : ∃ i : Fin 5, jetsPair i = d := by
  simp only [jetsSmall,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
def entries (e : ℕ) (H : Law) (j : Spot e) :=
  (slice H (jetsPair j.1).1 (jetsPair j.1).2).coeff j.2
theorem entries_ne (hn : H ≠ 0) (hm : degreeOf 2 H < p) (he : seedDegree H ≤ e)
    (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1) : entries e H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := jetsSmall_exists _ (jetsSmall_index hx hv d hd)
  have hh := slice_ne hm hd
  let P := slice H (d 0) (d 1)
  have ht : P.natDegree < e+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : entries e H (i,⟨P.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [entries,hi,jetIndex] at hv'
  exact hv'
theorem entries_coef (he : seedDegree H ≤ e) (i : Fin 5) (z : K) :
    coef (entries e H) (seed z) i = atom H (jetsPair i).1 (jetsPair i).2 z := by
  rw [atom,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((slice_degree ..).trans he)),
    ← Fin.sum_univ_eq_sum_range]
  rfl
theorem entries_eval (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1)
    (u v : XField) (z : K) : value5 (entries e H) u v (seed z) =
    eval ![u,v,seed z,seed (σ z)] H := by
  rw [value5,eval_slices _ (jetsSmall_index hx hv)]
  simp only [entries_coef he,jetsSmall,sum_insert (by decide : (0,0) ∉
    ({(1,0),(2,0),(0,1),(1,1)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,0) ∉ ({(2,0),(0,1),(1,1)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (2,0) ∉ ({(0,1),(1,1)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (0,1) ∉ ({(1,1)} : Finset (ℕ × ℕ))),sum_singleton]
  change atom H 0 0 z + atom H 1 0 z * u + atom H 2 0 z * u^2 +
    atom H 0 1 z * v + atom H 1 1 z * (u*v) = _
  unfold atom
  ring
theorem entries_apply (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1)
    {g : Decoders} {z : K} (hz : eval (point g z) H = 0) :
    value5 (entries e H) (algebraMap (Polynomial L) XField (liftPoly (g z)))
      (algebraMap (Polynomial L) XField (liftPoly (g z)).derivative)
      (RatFunc.C (algebraMap K L z)) = 0 := by
  change value5 (entries e H) _ _ (seed z) = 0
  have hh : (liftPoly (g z)).derivative = liftPoly (g z).derivative := Polynomial.derivative_map ..
  rw [entries_eval he hx hv,hh]
  exact hz
end Sheet
end Quartz71
end
end

/- QuartzLocal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {e : ℕ}
def sp (Q : Spot e → Polynomial L) (x : L) (i : Fin 5) : Vec e :=
  fun k => (Q (i,k)).eval x
def spD (Q : Spot e → Polynomial L) (x : L) (i : Fin 5) : Vec e :=
  fun k => (Q (i,k)).derivative.eval x
theorem coef_sp (Q : Spot e → Polynomial L) (x z : L) (i : Fin 5) :
    (coef Q (Polynomial.C z) i).eval x = atZ (sp Q x i) z := by
  rw [coef,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,atZ,sp]
theorem coef_spD (Q : Spot e → Polynomial L) (x z : L) (i : Fin 5) :
    (coef Q (Polynomial.C z) i).derivative.eval x = atZ (spD Q x i) z := by
  rw [coef,Polynomial.derivative_sum,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_pow,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
    Polynomial.eval_mul,Polynomial.eval_C]
  rfl
variable {Q : Spot e → Polynomial L} {f : Polynomial L} {x y z : L}
theorem hit₀ (hh : f.eval x = y)
    (he : value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![sp Q x 0,sp Q x 3,0] (f.derivative.eval x) z = 0 := by
  have ha : (value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  rw [form2,atZ_zero,zero_mul,add_zero]
  simpa only [value5,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,hh,sub_self,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),
    coef_sp] using ha
theorem hit₁ (hh : f.eval x = y) (hd : sp Q x 3 = 0)
    (he : value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] (f.derivative.eval x) z = 0 := by
  have ha : (value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x = 0 := by
    rw [he,map_zero,Polynomial.eval_zero]
  rw [form2,atZ_add]
  simp only [value5,pow_two,map_add,Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
    hh,sub_self,sub_zero,mul_zero,zero_mul,add_zero,zero_add,coef_spD,coef_sp,hd,atZ_zero] at ha
  linear_combination ha
theorem miss₀ (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0) (hd : sp Q x 3 = 0)
    (hr : sp Q x 4 = 0)
    (he : value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 1) ![sp Q x 1 - y • sp Q x 2,sp Q x 2] (f.eval x) z = 0 := by
  have hv : (value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  simp only [value5,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,coef_sp,ha,hd,hr,atZ_zero,zero_mul,zero_add,add_zero] at hv
  rw [form1,atZ_sub,atZ_smul]
  apply (mul_eq_zero.mp (show (f.eval x-y)*(atZ (sp Q x 1) z - y*atZ (sp Q x 2) z +
    atZ (sp Q x 2) z * f.eval x) = 0 from ?_)).resolve_left (sub_ne_zero.mpr hh)
  linear_combination hv
end Sheet
end Quartz71
end
end

/- QuartzChoose -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {e : ℕ} {κ : Type}
def Allowed (f : κ → Polynomial L) (a : κ → L) (x y : L) (e : ℕ) : Prop :=
  ∃ A : Station 2 1 e, A.x = x ∧ A.y = y ∧ ∀ z, A.covers (f z) (a z)
variable {f : κ → Polynomial L} {a : κ → L} {x y : L}
theorem of_slope {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x = y → form P ((f z).derivative.eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨x,y,true,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,rfl,rfl,?_⟩
  intro z hz
  change eval ![(f z).derivative.eval x,a z] (poly P) = 0
  rw [poly_eval]
  exact hh z hz
theorem of_value {P : Mat 1 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x ≠ y → form P ((f z).eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨x,y,false,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,rfl,rfl,?_⟩
  intro z hz
  change eval ![(f z).eval x,a z] (poly P) = 0
  rw [poly_eval]
  exact hh z hz
theorem allowed_of_primitive {Q : Spot e → Polynomial L}
    (hn : ∃ i, (Q i).eval x ≠ 0)
    (hq : ∀ z, value5 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0) :
    Allowed f a x y e := by
  by_contra hall
  have h₀ : (![sp Q x 0,sp Q x 3,0] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₀ hz (hq z))
  have ha : sp Q x 0 = 0 := congrFun h₀ 0
  have hd : sp Q x 3 = 0 := congrFun h₀ 1
  have h₁ : (![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₁ hz hd (hq z))
  have hr : sp Q x 4 = 0 := congrFun h₁ 2
  have h₂ : (![sp Q x 1 - y • sp Q x 2,sp Q x 2] : Mat 1 e) = 0 := by
    by_contra hn'
    exact hall (of_value hn' fun z hz => miss₀ hz ha hd hr (hq z))
  have hc : sp Q x 2 = 0 := congrFun h₂ 1
  have hb : sp Q x 1 - y • sp Q x 2 = 0 := congrFun h₂ 0
  rw [hc,smul_zero,sub_zero] at hb
  obtain ⟨⟨i,j⟩,hh⟩ := hn
  apply hh
  fin_cases i
  · exact congrFun ha j
  · exact congrFun hb j
  · exact congrFun hc j
  · exact congrFun hd j
  · exact congrFun hr j
theorem allowed_of_value5 {P : Spot e → XField} (hn : P ≠ 0)
    (hp : ∀ z, value5 P (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0)
    (x y : L) : Allowed f a x y e := by
  obtain ⟨Q,hu,hw⟩ := produce_primitive x y f a P hn hp
  exact allowed_of_primitive hu hw
end Sheet
end Quartz71
end
end

/- QuartzQuadratic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Sheet
theorem Input.quadratic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1)
    (hm : degreeOf 2 H < p) (hx : jetDegree H ≤ 2)
    (hc : Counts g Γ H) : Γ.card ≤ 3936 * seedDegree H + 23 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Allowed f l (anchor i) (symbol r i) (seedDegree H) := by
    exact allowed_of_value5 (f := f) (a := l) (entries_ne hn hm le_rfl hx hv)
      (fun z => entries_apply le_rfl hx hv (hc z z.property)) _ _
  unfold Allowed at ht
  choose A hx hy hw using ht
  exact h.station_count hΓ A hx hy fun z hz i => hw i ⟨z,hz⟩
theorem Input.quadratic_direct (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} {N : ℕ} (hir : Irreducible H) (hv : degreeOf 1 H = 1)
    (hx : jetDegree H ≤ 2)
    (hf : Fee (jetDegree H) (degreeOf 2 H) (degreeOf 3 H) N)
    (hc : Counts g Γ H) : Γ.card ≤ N := by
  have caps : degreeOf 2 H ≤ 750 ∧ degreeOf 3 H ≤ 30 ∧ 397*10^12 ≤ N := by
    generalize jetDegree H = x at hx hf
    generalize degreeOf 2 H = b at hf ⊢
    generalize degreeOf 3 H = c at hf ⊢
    cases hf <;> omega
  have hc' := h.quadratic hΓ hir.ne_zero hv.le (caps.1.trans_lt (by decide)) hx hc
  unfold seedDegree Soft.Twist.p at hc'
  omega
end Quartz71
end
end

/- IrisAxisCubic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem Host.axis_cubic (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 1496/100 ≤ E) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (l : InGraph P F H) (hy : planeY F = 1)
    (hx : planeX F ≤ 3) : Outcome c A₀ P z := by
  have b := q.axis_bounds he hv p hy.ge
  have ha : planeA F ≤ 11000 := by exact_mod_cast b.seedA
  have hb := b.seedB
  have hi := q.axisI
  rw [Entry.I,Dual.B] at hi
  have hi' := mul_le_mul_of_nonneg_right he b.front
  have hg := q.axisG
  have hg' := mul_le_mul_of_nonneg_right he (degreeG_nn q.parent)
  obtain ⟨G,j⟩ := Slope.represent l.lift l.proportional p q.labels
  obtain ⟨_,_,_,_,_,u,_⟩ := q.packet.input q.tuning.low q.tuning.high
  have hn := q.number
  have ha' := j.first.trans_lt (ha.trans_lt (show 11000 < p7000 by decide))
  apply q.small_front
  norm_num [val,unit,Certificate.rat,Census.scale] at hn ⊢
  by_cases h₂ : planeX F ≤ 2
  · have hh := u.quadratic q.sample j.irred.ne_zero ((j.slope.trans hy).le)
      ha' (j.width.trans_le h₂) j.samples
    unfold Quartz71.seedDegree Soft.Twist.p at hh
    rw [j.first,j.second] at hh
    have hv' := Nat.cast_le (α:=ℚ) |>.mpr hh
    push_cast at hv'
    have ha'' := b.seedA
    linarith only [hi,hg,hi',hg',hn,hb,b.one,hv',ha'',b.front]
  have h₃ : planeX F = 3 := by omega
  have hu := p.fee_le q.parent.size
  rw [hy,h₃,Plane.fee,θ] at hu
  norm_num at hu
  have hm : 42614129160 ≤ p7000*max (planeB F) 20+400010 :=
    (show 42614129160 ≤ p7000*20+400010 by decide).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right ..)) _)
  have hh := u.general_cubic q.sample hm j.irred.ne_zero ha' (j.width.trans_le hx)
    (j.slope.trans hy).le (by
      unfold Quartz71.seedDegree Soft.Twist.p p7000
      rw [j.first,j.second];omega) j.samples
  have hv' := Nat.cast_le (α:=ℚ) |>.mpr hh
  unfold p7000 at hv'
  push_cast at hv'
  rcases le_total (planeB F:ℚ) 20 with hl|hl
  · rw [max_eq_right hl] at hv'
    linarith only [hi,hg,hi',hg',hn,b.front,hv',hu]
  rw [max_eq_left hl] at hv'
  linarith only [hi,hg,hi',hg',hn,hb,b.one,hv',b.front]
end Iris71.Geo
end
end

/- IrisAxisClip -/
section
set_option maxHeartbeats 1250000
namespace Iris71.Dual
open Finset Census
variable {P : Phase} {C : Sheet} {z : Entry} {E r x f d : ℚ}
variable {ι κ : Type*} {I : Finset ι} {J : Finset κ} {s : ι → Sheet} {l : κ → Curve}
def Sheet.clip (C : Sheet) (h : 0 ≤ z.N) : Sheet :=
  ⟨min C.N z.N,C.n,C.H,le_min C.samples h,C.degree,C.height⟩
theorem Sheet.Span.clip (hc : C.Span P d) (h : 0 ≤ z.N) : (C.clip h).Span P d :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left C.N z.N) (reciprocal_nn _)) scale_pos.le).trans hc
theorem Allocation.clip (a : Allocation P E z I J s l) (h : 0 ≤ z.N) :
    Allocation P E z I J (fun i => (s i).clip h) l := by
  refine ⟨fun i hi ht => Sheet.Span.clip (a.cart i hi ht) h,a.curve,?_,a.charge⟩
  intro ht
  by_cases hb : ∀ i ∈ I, (s i).N ≤ z.N
  · apply (a.samples ht).trans
    apply add_le_add_left
    exact Finset.sum_le_sum (fun i hi => le_min le_rfl (hb i hi))
  push Not at hb
  obtain ⟨i,hi,hb⟩ := hb
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => (l j).samples)))
  exact (show z.N ≤ ((s i).clip h).N from le_min hb.le le_rfl).trans
    (Finset.single_le_sum (fun j _ => ((s j).clip h).samples) hi)
theorem Allocation.axis_parent (a : Allocation P E z I J s l)
    (hf : Frame P E) (hp : P.Tangent) (h : 0 ≤ z.N)
    (hx : 0 ≤ x) (hb : x*z.N ≤ B*f)
    (hs : ∀ i ∈ I, ∀ r, Active z r → (s i).Axis P r f) :
    P.AxisPaid z x := by
  apply (a.clip h).axis hf hp (fun i _ =>
    (mul_le_mul_of_nonneg_left (min_le_right (s i).N z.N) hx).trans hb)
  intro i hi r hr
  obtain ⟨d,hd,hc,hn,he⟩ := (hs i hi r hr).span
  exact ⟨d,hd,hc,hn,he.clip h⟩
end Iris71.Dual
end

/- IrisAxisPayment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem Host.axis_paid (q : Host c E P true z g s t Γ h I D sh cv)
    (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) (ht : c.Tangent)
    {x f : ℚ} (hx : 0 ≤ x) (hf : f = Plane.fee θ (planeX F) (planeY F))
    (h₆ : f ≤ 6) (hb : x*z.N ≤ B*f) : c.AxisPaid z x := by
  apply q.alloc.axis_parent q.frame ht q.charged.samples hx hb
  intro i hi r hr
  obtain ⟨J,Γ',s',a,he,hl,_⟩ := q.panels i hi hr.1
  have hs := q.alloc.cart i hi hr.1
  rw [he] at hs ⊢
  have hje := projected_dimension a.prime a.size a.seeds true
  exact (a.reads p.prime (hl p.mem) p.free hy).axis q.frame hs hr
    (by exact_mod_cast p.xy) (by exact_mod_cast hy) (surfaceN_nn hje.le)
    (projected_N a.prime a.size a.seeds true) hf h₆
end Iris71.Geo
end
end

/- IrisRadialSmall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def tinyFee : ℕ → ℕ → ℕ
  | 2,2 => 19
  | 3,2 => 57
  | 3,3 => 40
  | 4,3 => 168
  | 4,4 => 172
  | 5,3 => 6515
  | 5,4 => 3275
  | _,_ => 0
def TinyPrice : Prop :=
  ∀ {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {H : Raw}
    {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ}
    {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
    {k : ℕ},
    Host c E P true z g s t Γ h I D sh cv →
    ((c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂)) →
    dim (planeIdeal P) = 3 → PlaneLaw P F 1 → InGraph P F H →
    1 ≤ planeA F → 1 ≤ planeB F → planeA F ≤ 11000 → planeB F ≤ 2000 →
    k ∈ ([1,2,3,4,6,10,16,26,44,70] : List ℕ) →
    planeA F ≤ 500*k → planeB F ≤ 20*k →
    0 < tinyFee (planeX F) (planeY F) →
    Γ.card ≤ tinyFee (planeX F) (planeY F)*k^2*10^12
end Iris71.Geo.Radial
end
end

/- IrisAxisVote -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
def family (x y b : ℕ) : Family :=
  if y ≥ 2 ∨ x ≥ 6 then .full
  else if x = 5 then .weak
  else if b ≥ 6 then .front else .base
def floorG (E : ℚ) (x y : ℕ) := E * Plane.fee θ x y
def floorH (E : ℚ) (x y b : ℕ) :=
  floorG E x y/2 + E * Plane.a θ * b/(2*Dual.B)
def floorJ (E : ℚ) (x y a : ℕ) :=
  floorG E x y/2 + E * Plane.a θ * a/(2*Dual.A)
structure Vote (row : Axis) (E : ℚ) (x y a b : ℕ) (N : ℚ) : Prop where
  cls : row.family = family x y b
  G : val row.G ≤ floorG E x y
  H : val row.H ≤ floorH E x y b
  J : val row.J ≤ floorJ E x y a
  g : val row.g*N ≤ floorG E x y
  h : val row.h*N ≤ floorH E x y b
  j : val row.j*N ≤ floorJ E x y a
  paid : row.z = 0 ∨ (Plane.fee θ x y ≤ 6 ∧ val row.z*N ≤ Dual.B*Plane.fee θ x y)
def Voting (D₁ : Catalog) (E : ℚ) (lo hi : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K}
    {t Γ : Finset K} {h : ℕ} {N : ℚ},
    Packet g s t h → lo ≤ h → h ≤ hi → Γ ⊆ t → On g s P Γ →
    PlaneLaw P F 1 → InGraph P F H → TwoLight P →
    1 ≤ planeY F → (planeY F ≤ 2 → 4 ≤ planeX F) →
    1 ≤ planeA F → 1 ≤ planeB F → planeA F ≤ 11000 → planeB F ≤ 2000 →
    0 ≤ N → N ≤ 246 → N*Census.scale ≤ Γ.card →
    (planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 300000*(2130706433*planeB F+30100)) →
    (3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ 400000*(2130706433*planeB F+30100)) →
    ∃ i < D₁.size, Vote (D₁.item i) E (planeX F) (planeY F) (planeA F) (planeB F) N
def FirstVote := Voting Dual.Data.catalog880 E₁ 926 1239
def SecondVote := Voting Dual.Data.catalog1080 E₂ 1240 5304
end Radial
end Iris71.Geo
end
end

/- IrisAxisTicket -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
structure Ticket where
  x : ℕ
  y : ℕ
  al : ℕ
  ah : ℕ
  bl : ℕ
  bh : ℕ
  rate : ℕ
def Ticket.Valid (r : Ticket) (lo hi : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K}
    {t Γ : Finset K} {h : ℕ} {N : ℚ},
    Packet g s t h → lo ≤ h → h ≤ hi → Γ ⊆ t → On g s P Γ →
    PlaneLaw P F 1 → InGraph P F H → TwoLight P →
    planeX F = r.x → planeY F = r.y →
    r.al ≤ planeA F → planeA F ≤ r.ah → r.bl ≤ planeB F → planeB F ≤ r.bh →
    0 ≤ N → N ≤ 246 → N*Census.scale ≤ Γ.card →
    (planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 300000*(2130706433*planeB F+30100)) →
    (3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ 400000*(2130706433*planeB F+30100)) →
    N ≤ val r.rate
structure Book where
  size : ℕ
  row : ℕ → Ticket
def Book.Valid (b : Book) (lo hi : ℕ) : Prop := ∀ i < b.size, (b.row i).Valid lo hi
end Radial
end Iris71.Geo
end
end

/- AtlasVoteLink71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def firstColumn (y : ℕ) : ℕ := if y ≤ 2 then 4 else y
structure Site (x y a k : ℕ) : Prop where
  x0 : firstColumn y ≤ x
  x1 : x+2*y ≤ 18
  y0 : 1 ≤ y
  y1 : y ≤ 5
  a0 : 1 ≤ a
  a1 : a ≤ 11000
  k0 : 1 ≤ k
  k1 : k ≤ 2000
def Ticket.nextTo (u v : Ticket) : Bool :=
  decide ((u.y = v.y ∧ u.x = v.x ∧ u.al = v.al ∧ u.ah = v.ah ∧ v.bl = u.bh+1) ∨
    (u.bh = 2000 ∧ v.bl = 1 ∧
      ((u.y = v.y ∧ u.x = v.x ∧ v.al = u.ah+1) ∨
       (u.ah = 11000 ∧ v.al = 1 ∧
         ((u.y = v.y ∧ v.x = u.x+1) ∨
          (u.x+2*u.y = 18 ∧ v.y = u.y+1 ∧ v.x = firstColumn v.y))))))
def Ticket.beginAt (u : Ticket) : Bool :=
  decide (u.y = 1 ∧ u.x = 4 ∧ u.al = 1 ∧ u.bl = 1)
def Ticket.endAt (u : Ticket) : Bool :=
  decide (u.y = 5 ∧ u.x+2*u.y = 18 ∧ u.ah = 11000 ∧ u.bh = 2000)
def Ticket.pending (u : Ticket) (x y a k : ℕ) : Prop :=
  u.y < y ∨ (u.y = y ∧ (u.x < x ∨ (u.x = x ∧ u.al ≤ a ∧ (u.ah < a ∨ u.bl ≤ k))))
def Ticket.covers (u : Ticket) (x y a k : ℕ) : Prop :=
  x = u.x ∧ y = u.y ∧ u.al ≤ a ∧ a ≤ u.ah ∧ u.bl ≤ k ∧ k ≤ u.bh
theorem Site.start (p : Site x y a k) (h : u.beginAt = true) : u.pending x y a k := by
  obtain ⟨r,s,t,w⟩ := of_decide_eq_true h
  have hx := p.x0
  have ha := p.a0
  have hk := p.k0
  have hy := p.y0
  unfold firstColumn at hx
  unfold Ticket.pending
  split at hx <;> omega
theorem Site.stop (p : Site x y a k) (h : u.endAt = true) (he : u.pending x y a k) :
    u.covers x y a k := by
  obtain ⟨r,s,t,w⟩ := of_decide_eq_true h
  have hx := p.x1
  have ha := p.a1
  have hk := p.k1
  have hy := p.y1
  unfold Ticket.pending at he
  unfold Ticket.covers
  omega
theorem Site.step (p : Site x y a k) (h : u.nextTo v = true) (he : u.pending x y a k)
    (hn : ¬ u.covers x y a k) : v.pending x y a k := by
  have ha := p.a0
  have ha' := p.a1
  have hk := p.k0
  have hk' := p.k1
  unfold Ticket.pending at he ⊢
  unfold Ticket.covers at hn
  rcases of_decide_eq_true h with h|⟨h₁,h₂,h|⟨h₃,h₄,h|⟨a₀,b₀,c₀⟩⟩⟩
  · omega
  · omega
  · omega
  have hx := p.x1
  by_cases h' : v.y = y
  · rw [h'] at c₀
    have := p.x0
    omega
  omega
end Iris71.Geo.Radial
end
end

/- AtlasVoteCover71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def Book.linked (b : Book) : Bool :=
  decide (0 < b.size) && (b.row 0).beginAt && (b.row (b.size-1)).endAt &&
    allN (b.size-1) (fun i => (b.row i).nextTo (b.row (i+1)))
theorem Book.cover (h : b.linked = true) (p : Site x y a k) :
    ∃ i < b.size, (b.row i).covers x y a k := by
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at h
  obtain ⟨⟨⟨hn,h₀⟩,hf⟩,hs⟩ := h
  by_contra! he
  have hu : ∀ i < b.size, (b.row i).pending x y a k := by
    intro i hi
    induction i with
    | zero => exact p.start h₀
    | succ i ih =>
      exact p.step (hs i (by omega)) (ih (by omega)) (he i (by omega))
  exact he _ (by show b.size-1 < b.size; omega) (p.stop hf (hu _ (by omega)))
theorem Ticket.covers.cls (hc : u.covers x y a k)
    (hf : family u.x u.y u.bl = family u.x u.y u.bh) :
    family x y k = family u.x u.y u.bl := by
  obtain ⟨rfl,rfl,_,_,hk,hk'⟩ := hc
  unfold family at *
  by_cases h : u.y ≥ 2 ∨ u.x ≥ 6
  · simp [h]
  simp only [ite_eq_right h] at *
  by_cases h₅ : u.x = 5
  · simp [h₅]
  simp only [ite_eq_right h₅] at *
  split_ifs at * <;> first | rfl | contradiction | omega
end Iris71.Geo.Radial
end
end

/- AtlasVoteRat71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def entryOK (fixed unitCost rate top bottom : ℕ) : Bool :=
  decide (max (fixed * Dual.unit) (unitCost * rate) * bottom ≤ top * Dual.unit^2)
theorem entryOK_spec {f z : ℕ} (hc : entryOK f z n m d = true) (hd : 0 < d) :
    val f ≤ (m:ℚ)/d ∧ val z*val n ≤ (m:ℚ)/d := by
  have hu := Dual.unit_pos
  have h₀ := of_decide_eq_true hc
  have h₁ := (Nat.mul_le_mul_right d (le_max_left ..)).trans h₀
  have h₂ := (Nat.mul_le_mul_right d (le_max_right ..)).trans h₀
  have ha := Nat.cast_le (α:=ℚ) |>.mpr (Nat.le_of_mul_le_mul_right
    (show f*d*Dual.unit ≤ m*Dual.unit*Dual.unit by
      rw [mul_right_comm, mul_assoc m,←sq]
      exact h₁) hu)
  have hb := Nat.cast_le (α:=ℚ) |>.mpr h₂
  push_cast at ha hb
  unfold val rat
  constructor
  · exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr ha
  rw [div_mul_div_comm]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rw [←sq];exact hb)
def numeratorF (x y : ℕ) := 14448*x+29564*y
def numeratorSide (x y s b : ℕ) := 2*s*numeratorF x y+14448*73576*b
def denominatorSide (s : ℕ) := 4*44012*s
theorem fee_num (x y : ℕ) : Plane.fee θ x y = (numeratorF x y:ℚ)/44012 := by
  unfold Plane.fee θ numeratorF
  push_cast
  ring
theorem g_num (n d x y : ℕ) :
    floorG ((n:ℚ)/d) x y = (↑(n*numeratorF x y):ℚ)/↑(d*44012) := by
  rw [floorG,fee_num,div_mul_div_comm]
  push_cast
  rfl
theorem h_num (n d x y k : ℕ) :
    floorH ((n:ℚ)/d) x y k =
      (↑(n*numeratorSide x y 99004 k):ℚ)/↑(d*denominatorSide 99004) := by
  unfold floorH floorG Plane.fee Plane.a θ B numeratorSide numeratorF denominatorSide
  push_cast
  ring
theorem j_num (n d x y a : ℕ) :
    floorJ ((n:ℚ)/d) x y a =
      (↑(n*numeratorSide x y 1408004 a):ℚ)/↑(d*denominatorSide 1408004) := by
  unfold floorJ floorG Plane.fee Plane.a θ A numeratorSide numeratorF denominatorSide
  push_cast
  ring
end Iris71.Geo.Radial
end
end

/- AtlasVoteVerify71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def rowValid (r : Axis) (u : Ticket) (n d : ℕ) : Bool :=
  decide (r.family = family u.x u.y u.bl ∧ family u.x u.y u.bl = family u.x u.y u.bh) &&
  entryOK r.G r.g u.rate (n*numeratorF u.x u.y) (d*44012) &&
  entryOK r.H r.h u.rate (n*numeratorSide u.x u.y 99004 u.bl) (d*denominatorSide 99004) &&
  entryOK r.J r.j u.rate (n*numeratorSide u.x u.y 1408004 u.al) (d*denominatorSide 1408004) &&
  (decide (r.z = 0) ||
    (decide (numeratorF u.x u.y ≤ 6*44012) &&
      entryOK 0 r.z u.rate (99004*numeratorF u.x u.y) (44012*44012)))
theorem rowValid_vote (h : rowValid r u n d = true) (hd : 0 < d) :
    Vote r (↑n/d) u.x u.y u.al u.bl (val u.rate) ∧
    family u.x u.y u.bl = family u.x u.y u.bh := by
  simp only [rowValid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hc,hf⟩,hg⟩,hh⟩,hj⟩,hz⟩ := h
  have hg' := entryOK_spec hg (by positivity)
  have hh' := entryOK_spec hh (by unfold denominatorSide;positivity)
  have hj' := entryOK_spec hj (by unfold denominatorSide;positivity)
  rw [←g_num] at hg'
  rw [←h_num] at hh'
  rw [←j_num] at hj'
  refine ⟨⟨hc,hg'.1,hh'.1,hj'.1,hg'.2,hh'.2,hj'.2,?_⟩,hf⟩
  rcases hz with hz|⟨hz,hk⟩
  · exact .inl hz
  refine .inr ⟨?_,?_⟩
  · rw [fee_num,div_le_iff₀ (by norm_num)]
    exact_mod_cast hz
  have he := (entryOK_spec hk (by decide)).2
  rw [fee_num,B,div_mul_div_comm]
  push_cast at he
  norm_num
  exact he
end Iris71.Geo.Radial
end
end

/- AtlasVoteCertified71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def Book.certified (b : Book) (C : Catalog) (n d : ℕ) (idx : ℕ → ℕ) : Bool :=
  b.linked && allN b.size (fun i =>
    decide (idx i < C.size) && rowValid (C.item (idx i)) (b.row i) n d)
def guardRow : Ticket := ⟨6,6,0,0,0,0,24600000000⟩
def Outside (C : Catalog) (n d j : ℕ) : Bool :=
  decide (j < C.size) && rowValid (C.item j) guardRow n d && decide ((C.item j).z = 0)
theorem Book.gather {idx : ℕ → ℕ} (hc : b.certified C n d idx = true) (hd : 0 < d)
    (p : Site x y a k) :
    ∃ i < b.size, ∃ j < C.size, (b.row i).covers x y a k ∧
      Vote (C.item j) ((n:ℚ)/d) (b.row i).x (b.row i).y
        (b.row i).al (b.row i).bl (val (b.row i).rate) ∧
      (C.item j).family = family x y k := by
  simp only [certified,Bool.and_eq_true,allN_eq] at hc
  obtain ⟨hl,hu⟩ := hc
  obtain ⟨i,hi,hs⟩ := Book.cover hl p
  obtain ⟨hq,hr⟩ := hu i hi
  obtain ⟨hv,hf⟩ := rowValid_vote hr hd
  exact ⟨i,hi,_,of_decide_eq_true hq,hs,hv,hv.cls.trans (hs.cls hf).symm⟩
end Iris71.Geo.Radial
end
end

/- AtlasVoteWide71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
variable {x' y' a' k' : ℕ} {N' : ℚ}
theorem Vote.relax (h : Vote r E x' y' a' k' N') (he : 0 ≤ E)
    (hp : r.family = family x y k)
    (hf : Plane.fee θ x' y' ≤ Plane.fee θ x y) (ha : a' ≤ a) (hk : k' ≤ k) (hn : N ≤ N')
    (hz : r.z = 0 ∨ Plane.fee θ x y ≤ Plane.fee θ x' y') : Vote r E x y a k N := by
  have hg : floorG E x' y' ≤ floorG E x y := mul_le_mul_of_nonneg_left hf he
  have hq := div_le_div_of_nonneg_right hg (by norm_num : (0:ℚ) ≤ 2)
  have hu := mul_nonneg he Dual.slope.ap.le
  have hh : floorH E x' y' k' ≤ floorH E x y k :=
    add_le_add hq (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hu)
      (mul_pos (by norm_num) Dual.B_pos).le)
  have hj : floorJ E x' y' a' ≤ floorJ E x y a :=
    add_le_add hq (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hu)
      (mul_pos (by norm_num) Dual.A_pos).le)
  refine ⟨hp,h.G.trans hg,h.H.trans hh,h.J.trans hj,
    (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.g.trans hg),
    (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.h.trans hh),
    (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.j.trans hj),?_⟩
  rcases h.paid with hz'|⟨h₁,h₂⟩
  · exact .inl hz'
  rcases hz with hz'|hz'
  · exact .inl hz'
  exact .inr ⟨hz'.trans h₁,(mul_le_mul_of_nonneg_left hn (val_nn _)).trans
    (h₂.trans (mul_le_mul_of_nonneg_left hf Dual.B_pos.le))⟩
theorem exterior_vote (h : Outside C n d j = true) (hd : 0 < d)
    (he : 19 ≤ x+2*y ∨ 6 ≤ y) (hxy : y ≤ x) (hn : N ≤ 246) (hy : 1 ≤ y) :
    ∃ i < C.size, Vote (C.item i) (↑n/d) x y a k N := by
  simp only [Outside,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hj,hr⟩,hz⟩ := h
  have hf : family x y k = Family.full := by
    unfold family
    rw [ite_eq_left (by omega : y ≥ 2 ∨ x ≥ 6)]
  refine ⟨j,hj,(rowValid_vote hr hd).1.relax (by positivity) ?_ ?_ (Nat.zero_le _) (Nat.zero_le _) ?_ (.inl hz)⟩
  · rw [hf]
    exact (rowValid_vote hr hd).1.cls
  · change Plane.fee θ 6 6 ≤ Plane.fee θ x y
    have hx : (y:ℚ) ≤ x := by exact_mod_cast hxy
    unfold Plane.fee θ
    rcases he with h₀|h₀
    · have hw : (19:ℚ) ≤ x+2*y := by exact_mod_cast h₀
      linarith only [hw,Nat.cast_nonneg (α:=ℚ) y]
    have hw : (6:ℚ) ≤ y := by exact_mod_cast h₀
    linarith only [hw,hx]
  exact hn.trans (by norm_num [guardRow,val,rat,unit])
end Iris71.Geo.Radial
end
end

/- IrisBook880 -/
section
namespace Iris71.Geo.Radial
open Iris71.Certificate
def book880 : Book :=
  ⟨1427, fun i => ⟨
    entry 5 0x21084210841ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6314a5294a5294a5294a5294a5294a5294a5294a5294a5294a52954a5294a529494a5294a5294a5294a5084210842108421084210842108420e739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318a52118c6318c6318b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a5294a5294a529294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294210842108421084210842108421084210842108421084210842108421084210739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c52908318dce739ce6b5ad6b5ad6b18c6318c6318c62d6b5ad6b5ad6b5ad6b5ad6a5294a5294a5294a5294a5294a5294a5294a5294a5294a529294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52942108421084210842108421084210842108421084210842108421084210842108420e739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52948421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421210841ef7bdef739ce739ce735ad6b5ad6b58c6318c6318c6316b5ad6b5ad6b5ad6b5a94a5294a5294a5294a5294a529294a5294a5294a5294a5294a5294a5084210842108421084210842108420e739ce739ce739ce739ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a521084210842108421084210842108421084210842108421084210842108421084210842108421084 i,
    entry 3 0x16db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492491b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d2492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492489249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249 i,
    entry 14 0x226189840510144015005400100062618986261898626101440510144051014401500540150054015000400100040010006261898626189862618986261898405101440510144051014405101440150054015005401500540150054001000400100040010004001000626189862618986261898626189862618984051014405101440510144051014405101440150054015005401500540150054015005400100040010004001000400100040010004001014405101440150054015000400100040510144051014405100540150054015005400100040010004001014405101440510144051014405100540150054015005401500540150004001000400100040010004001898626189862618986261898626189862618986261898405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540010004001000400100040010004001000400100040018986261898626189862618986261898626189862618986261898405101440510144051014405101440510144051014405101440510054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400189862618984051014405100040010006261898626189862610144051014405101440010004001000400189862618986261898626189862610144051014405101440510144051000400100040010004001000400189862618986261898626189862618986261898626189862610144051014405101440510144051014405101440510144051000400100040010004001000400100040010004001000400101440510144051014405101440510144051014405101440510144051014401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004051014405101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005401500540150054001000400100040010004001000400100040010004001000400100040010004051014405101440510144051014405101440510144051014405101440510144051005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040018986261014405100040018986261898405101440510004001000626189862618984051014405101440010004001000626189862618986261898405101440510144051014400100040010004001000626189862618986261898626189862618986261898626101440510144051014405101440510144051014405101440010004001000400100040010004001000400100040018986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051014405101440510054015005401500540150054015005401500540150054015005401500540150004001000400100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000405101440510144051014405101440510144051014405101440510144051014405101440510144051005401500540150054015005401500540150054015005401500540150054015005401500540150054001000400100040010004001000400100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051014405101440510144051014405101440510144051005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001000400100040010004001000400100040018986261898626189862618986261898626189862618986261898626189862618986261898626189862618986261898626101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510144051005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400101440510004001898626101440510004001898626189840510144051000400100062618986261014405101440010004001898626189862610144051014405100040010004001898626189862618984051014405101440510004001000400100062618986261898626189862610144051014405101440510144001000400100040010004001898626189862618986261898626101440510144051014405101440510004001000400100040010004001898626189862618986261898626101440510144051014405101440510004001000400100040010004001898626189862618986261898626189862618984051014405101440510144051014405101440510004001000400100040010004001000400100062618986261898626189862618986261898626189862618986261898626189862618986261898626189862618986261898626101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510144051014401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004051014405101440510144051014405101440510144051014405101440510144051014405101440510054015005401500540150054015005401500540150054015005401500540150054015005401500540010004001000400100040010004001000400100040010004001000400100040010004001000400189862618986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405101440510054015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001 i,
    entry 14 0x2af8abe2260898005001400140052af8abe2af8abe2af889822608982260898005001400500140050005001400500140052af8abe2af8abe2af8abe2af8abe2260898226089822608982260898005001400500140050014005001400140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2260898226089822608982260898226089800500140050014005001400500140050014001400500140050014005001400500140050014abe2af8abe0050014005000500140052af8abe2af8abe2af801400500140050014001400500140050014abe2af8abe2af8abe2af8abe2af801400500140050014005001400500050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822608982260014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2260898226001400500142af8abe2af8abe2af889822608982260898005001400500140050abe2af8abe2af8abe2af8abe2af889822608982260898226089822600140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0050014005001400500140050014005001400500140050014005001400500140014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af889822600140050abe2af8abe2260898226001400500142af8abe2af8abe22608982260898005001400500142af8abe2af8abe2af8abe2260898226089822608980050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822608980050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe00500140050014005001400500140050014005001400500140050014005001400500050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050014005001400500140050014001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af80140050abe2af889822600140050abe2af8abe2260898226001400500142af8abe2af8898226089800500140050abe2af8abe2af88982260898226001400500140050abe2af8abe2af8abe226089822608982260014005001400500142af8abe2af8abe2af8abe2af88982260898226089822608980050014005001400500140050abe2af8abe2af8abe2af8abe2af889822608982260898226089822600140050014005001400500140050abe2af8abe2af8abe2af8abe2af889822608982260898226089822600140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050014005001400500140050014001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014 i,
    entry 8 0x201020102010201050403020105040302010504030201050403020108070605040302010807060504030201080706050403020108070605040302010a0908070605040302010a0908070605040302010a0908070605040302010c0a090807060504030201030201030201030201050403020105040302010504030201080706050403020108070605040302010907060504030201100e0c0a090807060504030201100e0c0a090807060504030201100e0c0a090807060504030201100e0c0a0908070605040302011512100e0c0a0908070605040302011512100e0c0a0908070605040302011512100e0c0a0908070605040302011512100e0c0a09080706050403020174016c0103020103020103020105040302010504030201050403020108070605040302010807060504030201080706050403020112100e0c0a09080706050403020112100e0c0a09080706050403020112100e0c0a0908070605040302011c181512100e0c0a0908070605040302011c181512100e0c0a0908070605040302011c181512100e0c0a090807060504030201201c181512100e0c0a090807060504030201201c181512100e0c0a090807060504030201201c181512100e0c0a09080706050403020125201c181512100e0c0a09080706050403020125201c181512100e0c0a0908070605040302012b25201c181512100e0c0a09080706050403020163015a01b85201030103010301050301050301050301080402010804020108040201110b07040201110b07040201110b07040201201c1815100e0c090705030201201c1815100e0c090705030201201c1815100e0c09070503020125201c1815100e0b08060403020125201c1815100e0b08060403020125201c1815100e0b0806040302013a322b25201c181512100e0c0907050302013a322b25201c181512100e0c0907050302013a322b25201c181512100e0c090705030201433a322b25201c181512100e0b080604030201433a322b25201c181512100e0b080604030201433a322b25201c181512100e0b080604030201594d433a322b25201c181512100e0c0a09070504030201594d433a322b25201c181512100e0c0a09070504030201594d433a322b25201c181512100e0c0a0907050403020167594d433a322b25201c181512100e0c0a09080706050403020167594d433a322b25201c181512100e0c0a09080706050403020167594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a09080706050403020103010301060106010601080601080601080601120501120501120501230d0401230d0401230d040127180b040127180b040127180b0401503d27180b0401503d27180b0401503d27180b04015c482f1b0f0803015c482f1b0f0803015c482f1b0f080301603d27180d070301603d27180d070301603d27180d0703017b603d2719110b070402017b603d2719110b070402017b603d2719110b070402019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a322b25201f1506019e897767594d433a322b25201f1506019e897767594d433a322b25201f1506019e897767594d433a322b25201f150601 i,
    entry 11 0x1f4000fd0003f4000fd0003f4002003004007e800400600800fd000800c01001fa001001802003f400380600a01001802003f400380600a01001802003f400380600a01001802003f400380600a01001802003f400480800e0180280400600800fd00120200380600a01001802003f400480800e0180280400600800fd00160240400700c01402003004007e8002003f4001001fa000800fd000800c01001fa001001802003f4002003004007e800700c01402003004007e800700c01402003004007e800800c01402003004007e800f01a02c0480800e0180280400600800fd001e0340580901001c0300500800c01001fa003c0680b0120200380600a01001802003f400780d0160240400700c01402003004007e801402203c0680b0120200380600a01001802003f400a01101e0340580901001c0300500800c01001fa00500880f01a02c0480800e0180280400600800fd00280440780d0160240400700c01402003004007e8073fa01afe8002003f4001001fa000800fd000800c01001fa001001802003f4002003004007e800700c01402003004007e800700c01402003004007e800700c01402003004007e801101e0340580901001c0300500800c01001fa00440780d0160240400700c01402003004007e801101e0340580901001c0300500800c01001fa006c0b81402203c0680b0120200380600a01001802003f400d8170280440780d0160240400700c01402003004007e801b02e0500880f01a02c0480800e0180280400600800fd003e06c0b81402203c0680b0120200380600a01001802003f400f81b02e0500880f01a02c0480800e0180280400600800fd003e06c0b81402203c0680b0120200380600a01001802003f401201f03605c0a01101e0340580901001c0300500800c01001fa00900f81b02e0500880f01a02c0480800e0180280400600800fd00540900f81b02e0500880f01a02c0480800e0180280400600800fd00c5f402cfd016e147e8002fa000be8002fa0010017d000800be8004005f4003803003f4003803003f4003803003f400800a00c00c00fd002002803003003f400800a00c00c00fd003e06c0b81401e0340580800c01001001fa007c0d81702803c0680b01001802002003f400f81b02e0500780d01602003004004007e802403e06c0b81401e0340500700a00c01001fa00900f81b02e0500780d01401c02803004007e802403e06c0b81401e0340500700a00c01001fa00e41882a04807c0d8170280440780d01602003004004007e80390620a81201f03605c0a01101e0340580800c01001001fa00e41882a04807c0d8170280440780d01602003004004007e80420720c41502403e06c0b81402203c0680a00e01401802003f40210390620a81201f03605c0a01101e0340500700a00c01001fa01081c8310540900f81b02e0500880f01a0280380500600800fd00b0130210390620a81201f03605c0a01101e0340580901001802003004007e80580981081c8310540900f81b02e0500880f01a02c0480800c01001802003f402c04c0840e41882a04807c0d8170280440780d0160240400600800c01001fa01982c04c0840e41882a04807c0d8170280440780d0160240400700c01402003004007e80660b0130210390620a81201f03605c0a01101e0340580901001c0300500800c01001fa01982c04c0840e41882a04807c0d8170280440780d0160240400700c01402003004007e80880ec1982c04c0840e41882a04807c0d8170280440780d0160240400700c01402003004007e80880ec1982c04c0840e41882a04807c0d8170280440780d0160240400700c01402003004007e80880ec1982c04c0840e41882a04807c0d8170280440780d0160240400700c01402003004007e80880ec1982c04c0840e41882a04807c0d8170280440780d0160240400700c01402003004007e8002fa000be8005fa0017e8005fa001c02fd000e017e800700bf4008804fa0044027d0022013e802201800fe802201800fe802201800fe802602e02801fd004c05c05003fa00980b80a007f402783c04c05c05003fa013c1e02602e02801fd009e0f01301701400fe805b08e0b80d00e00e00be805b08e0b80d00e00e00be805b08e0b80d00e00e00be805f0780980b80c00c00be805f0780980b80c00c00be805f0780980b80c00c00be807a0be0f01301802002803003003f403d05f0780980c01001401801801fa01e82f83c04c0600800a00c00c00fd013a2203b0660b0130210390620a81201f03605c0a01101e0340580901001c0300500800c01001fa0274440760cc160260420720c41502403e06c0b81402203c0680b0120200380600a01001802003f404e8880ec1982c04c0840e41882a04807c0d8170280440780d0160240400700c01402003004007e809d1101d8330580981081c8310540900f81b02e0500880f01a02c0480800e0180280400600800fd013a2203b0660b0130210390640980c0100160240400700c01402003004007e809d1101d8330580981081c83204c0600800b0120200380600a01001802003f404e8880ec1982c04c0840e4190260300400580901001c0300500800c01001fa0274440760cc160260420720c41502403e0780a005fa0274440760cc160260420720c41502403e0780a005fa0274440760cc160260420720c41502403e0780a005fa0274440760cc160260420720c41502403e0780a005 i,
    entry 35 0x16e918d802601c75565ba46360098071d5596e918d802601c75565ba463600999eadd2f6e918d80260871322c9ed1798e8fe0caa4517c76cef2dd231b004c10e264593da2f31d1fc19548a2f8ed9de5ba4636009821c4c8b27b45e63a3f832a9145f1db3bcb748c6c01337e5ab7656b37e6c497a373578eca5db1b6e918d8026c2f31594bb43dbfe93d3dceb91fe7020fe31a81bb3c25741f61815b2bb896e918d8026c2f31594bb43dbfe93d3dceb91fe7020fe31a81bb3c25741f61815b2bb896e918d8026c2f31594bb43dbfe93d3dceb91fe7020fe31a81bb3c25741f61815b2bb896e918d8025bf4731ec9be1a6fa8ffa0395f19e09de7225fc9517c3b869d8e840f795896e918d80250e8f3c24887afa438df4cd1fd15acae1621f072cfc425701104816c18ca2f569f5895dfa9d286dba463600943a3cf09221ebe90e37d3347f456b2b85887c1cb3f1095c0441205b06328bd5a7d62577ea74a1b6e918d80250e8f3c24887afa438df4cd1fd15acae1621f072cfc425701104816c18ca2f569f5895dfa9d286dba463600a216258372110c798235f1f742c53ca2985877766475090113ba20624a1bcbf221b08d784beb2cae7371c486dd231b0044da9e5ee84c5ab64d6e918d80226d4f2f74262d5b26b748c6c010cb5471fe06139435dba46360086e7c3e0f05c841721f919652fbd26ee826b748c6c010dcf87c1e0b9082e43f232ca5f7a4ddd04d6e918d8020eceb90abfe91d6857b52f18faef02e464edd231b0043610350e8321cccd2ff6121e29f0b5ef14bc2b0e19574f75619ce340bfe1add231b0043610350e8321cccd2ff6121e29f0b5ef14bc2b0e19574f75619ce340bfe1add231b004b555ad1980435787af99a0a2b9e56b6e5f3ad30f15a72633ed62de51de2b6dd231b004de6bafb196c93a8d9248bbbac6094905693f8f9347e7b05723a0f02a4bca1d2fa9b2b36e8d63616b08bbd4ad0880a66d9638b1c2dba4636009bcd75f632d92751b249177758c12920ad27f1f268fcf60ae4741e05497943a5f536566dd1ac6c2d61177a95a11014cdb2c716385b748c6c01379aebec65b24ea364922eeeb18252415a4fe3e4d1f9ec15c8e83c0a92f2874bea6cacdba358d85ac22ef52b4220299b658e2c70b6e918d8026211b1d649ca8c8838f3cbd430fedcb0ec1f139083f3c999bfa9763f86b20e6605286dc0d33fbd36aef12656a967f548cfad40fe2dd231b004fd3dde1a92cdc506d1c42ebc4627433f35c2fef83f57728980f0e934444ddc532c5b4b75f9f8576c3fbf982d2b8f74e98de8e33b30944fd1e5ee001c716e918d8027e9eef0d4966e28368e2175e2313a19f9ae17f7c1fabb944c078749a2226ee29962da5bafcfc2bb61fdfcc1695c7ba74c6f4719d984a27e8f2f7000e38b748c6c013f4f7786a4b37141b4710baf1189d0cfcd70bfbe0fd5dca2603c3a4d11137714cb16d2dd7e7e15db0fefe60b4ae3dd3a637a38cecc2513f4797b80071c5ba4636009c63822251f962d1022cf814534381fa380834ccd852e99649239c918ee13b78b26aed6ca117a0ed463809c99d927c57b0f1560f25f9bfd962bac076152dd231b0024af21c32b748c6c0087e9922e6dd231b0044cde951384ed428db6e918d802266f4a89c276a146db748c6c011337a544e13b50a36dba4636008930756270a38641b20427343dbe7829e8bb748c6c011260eac4e1470c8364084e687b7cf053d176e918d80224c1d589c28e1906c8109cd0f6f9e0a7a2edd231b004583eff2d877d7c07907e9720da01a56e933e6dc886c794e85686eb89eb436dd231b004583eff2d877d7c07907e9720da01a56e933e6dc886c794e85686eb89eb436dd231b004583eff2d877d7c07907e9720da01a56e933e6dc886c794e85686eb89eb436dd231b005386440e2a0f2eff253890c943a5fc5610044167e85a850bd218b012ae72b5f626d4ebbd3f7859a776d21e4ee8e250f25c5bcf2143732c289db748c6c014e191038a83cbbfc94e243250e97f1584011059fa16a142f4862c04ab9cad7d89b53aef4fde1669ddb48793ba38943c9716f3c850dccb0a276dd231b005386440e2a0f2eff253890c943a5fc5610044167e85a850bd218b012ae72b5f626d4ebbd3f7859a776d21e4ee8e250f25c5bcf2143732c289db748c6c0132532ae562d4a776942acc79367a4215c6aec60963bdc9ccdfa9378607d336222cde28bf9ac82a5765237a9ad9f6659b58f0335b6ad2c2ea9550bb0f9128e5c54e14f874210f6e918d80264a655cac5a94eed285598f26cf4842b8d5d8c12c77b9399bf526f0c0fa66c4459bc517f359054aeca46f535b3eccb36b1e066b6d5a585d52aa1761f2251cb8a9c29f0e8421edd231b004baca6e3b8935c51d506d7e2ab1e172dc543a39a40c070c3a48d2daddf629182a742182f2cdcdb45c2d66e5cb3d485c9d5ea68857aab188e3c5308e1440a17a0e7b13a874bbddba46360092b13f27d146459919fdf03a13bd136970f704a82c72d9bed70b1a6b8642fb3758c03c5b1914234b23403e455e05b22baab4eaa2153560ddeca293cc7913d15797526a3472834b66d59476e918d8024ac4fc9f4519166467f7c0e84ef44da5c3dc12a0b1cb66fb5c2c69ae190becdd6300f16c64508d2c8d00f9157816c8aeaad3aa8854d58377b28a4f31e44f455e5d49a8d1ca0d2d9b5651dba4636009148fed011041fdf25f67963123c31406c86e90b9100d6a9d3f75a0c4144e32c1cc32f59cf9791cafb725219593795e82a222584e5240669caa08470655392e9c88262f4d60b4a8d76d996e918d80241a229f842d6ef67d7f6440ef8e8ceb6849c00fb6e433a75874a645ec1caec375efbd17e00ac36aa8fcdf025375c7b22a385453f93fea32bfa72127fcd4c94a414c95d88130d2539b7b4a3e660b8ab748c6c0120d114fc216b77b3ebfb22077c74675b424e007db7219d3ac3a5322f60e5761baf7de8bf00561b5547e6f8129bae3d9151c2a29fc9ff5195fd39093fe6a64a520a64aec40986929cdbda51f3305c55ba4636009a70b5b891c47f5bbe0dea7bc43ecdb1cfb72bc58644dcdd005bd9792fe203182bf1486070705a6bc80c130d503d345ba9386b6c650b26533e9e06d9f9d3566eeeca5db89e024a1ef9afa91265fb651c7cf3665ba4636003e4b3ffeb6e918d800e387163e5ba46360074b2474a266f09640edd231b004d3307fd5b748c6c0134cc1ff56dd231b004d3307fd5b748c6c00f956c409649d6d3eedba4636007cab6204b24eb69f76dd231b003e55b10259275b4fbb6e918d80231209074b7fdbc93c6d034c2336e918d80231209074b7fdbc93c6d034c2336e918d80231209074b7fdbc93c6d034c2336e918d802223cb8ce3c3961289723878224d6681e2c95929de9adba463600888f2e338f0e584a25c8e1e089359a078b2564a77a6b6e918d802223cb8ce3c3961289723878224d6681e2c95929de9adba463600884928bd30319a7dc9de407191be2bacd88655ddd3a0c4002a3d99dab6d12adad6557b5ad616654becab63593eff1e95a72ed5e59b748c6c011092517a606334fb93bc80e3237c5759b10cabbba7418800547b33b56da255b5acaaf6b5ac2cca97d956c6b27dfe3d2b4e5dabcb36e918d8022124a2f4c0c669f7277901c646f8aeb3621957774e831000a8f6676adb44ab6b5955ed6b5859952fb2ad8d64fbfc7a569cbb57966dd231b004561fd25b81ec1cf2cf1974347dbf18a00d3a835cdb55fdbfa398c78a71ef18aae9c01abe887ed759855dcc6943384d79286709af2479559acb748c6c011587f496e07b073cb3c65d0d1f6fc628034ea0d736d57f6fe8e631e29c7bc62aba7006afa21fb5d66157731a50ce135e4a19c26bc91e5566b2dd231b004561fd25b81ec1cf2cf1974347dbf18a00d3a835cdb55fdbfa398c78a71ef18aae9c01abe887ed759855dcc6943384d79286709af2479559acb748c6c011c7a248420522b604bbb7d0afd6e916461acc2cab47986b11655acd456e69562b40f1a9e3992b6532de90ae254646f774f4d3b15a8d17d48691aca0899a57d7462d448669f40870f553fadd231b00471e892108148ad812eedf42bf5ba459186b30b2ad1e61ac45956b3515b9a558ad03c6a78e64ad94cb7a42b895191bddd3d34ec56a345f521a46b28226695f5d18b51219a7d021c3d54feb748c6c011ab7e58c6009aa9a1bb359bb7f6dd073e2eca73f2671836aa1ccac7b7220a557f2f1ee9d0c61b7130a6bef1a505138ec4ecff8e068c4ca7d29196b9891a557331c54473bd326870f553fadd231b0045c26243c7f5c70b12eb5d97115b414ccea32c6ece975dea7971cb45855dad509a9f2c28f58f66e4a39a7ccc90944b7e130769a80a6237b1dc446d739b08d84e8bdcfb6ee62a1f6ddcc543e1caa0a36e918d8022e13121e3fae3858975aecb88ada0a667519637674baef53cb8e5a2c2aed6a84d4f96147ac7b37251cd3e66484a25bf0983b4d405311bd8ee2236b9cd846c2745ee7db773150fb6ee62a1f0e55051b748c6c0115663d5a9f9540917ba5d070ce6c1a78e40c963acca5748ee6112cb952c9b537ddbd30a32968c0126e070a9a3eacb7744ba7bd62697e7fa1ad10c4bf62234bad8933ecdb7f8c7d9b6ff18f872a828dba4636009695f85f90f99b91e9f439a89139911b1fb6a5a76f2cc5261c9696ec3b6822aeaea31553121392c9bcb1a32531bd2841a3c94f1f347013d4b28668117cd0a34297d9dbddb9ed429e64ff6889e81884e4c424841c9884908393109210716352e8edd231b004b4afc2fc87ccdc8f4fa1cd4489cc88d8fdb52d3b79662930e4b4b761db4115757518aa98909c964de58d19298de9420d1e4a78f9a3809ea59433408be6851a14becedeedcf6a14f327fb444f40c42726212420e4c424841c988490838b1a97476e918d80256ecf85ec36a3cbe57bfd5255ee4348baa9a5e80bb9b0e1f00515b9c16708aa4e99a8149b6402fa6a8b9eee4be47d9888e260fa451a2e280e217347b884252d0afa769afd1f909fc0fc7a223836b03927b2bf2724f657e4e49ecafc9c58d4ba3b748c6c012596d0792149a32e03c21856066f4cd3cb2cc9b002b97ae488e3ac3bc529252eafe4949c196856d2f608ab823d286ef74665d9a8486346764505a04c4a2012e520d4026e402673577dce8e53aeb081c7a8cc1238940080e707fcd7acdfdd6aed9bdd56e3d37873c89c6ec6d5e3add231b004965b41e485268cb80f08615819bd334f2cb326c00ae5eb92238eb0ef14a494babf92527065a15b4bd822ae08f4a1bbdd199766a1218d19d91416813128804b94835009b90099cd5df73a394ebac2071ea33048e25002039c1ff35eb37f75abb66f755b8f4de1cf2271bb1b578eb748c6c0123289faa210385d413bb6b2c446e691e81ecafbac739787859ddabe19e5d6524537a209ae9200e52d2727d223991973f46043a37285631dd5d05f282d99ffc21071400eff73c734169220e54045fa1c7e9416538ae8c96670d1e8a00e0b679a61c0064cc937de813606f98dcafedd231b004d61fdef08b377fcbafbc4fda4dc9780531b42fe081b6078b63d4b22fb0b2d4b5451bca6bcc9ec349df81c1e8a107373d0e8286f2a06a524ac40ccd97cc7bbb898e0f82409401eba78c543e415a408712291390e255efe09c536a8f638c6773fe71ee196b0e4af52df1cbd3e4a139d288b887488d13a2dd231b004d61fdef08b377fcbafbc4fda4dc9780531b42fe081b6078b63d4b22fb0b2d4b5451bca6bcc9ec349df81c1e8a107373d0e8286f2a06a524ac40ccd97cc7bbb898e0f82409401eba78c543e415a408712291390e255efe09c536a8f638c6773fe71ee196b0e4af52df1cbd3e4a139d288b887488d13a2dd231b004d61fdef08b377fcbafbc4fda4dc9780531b42fe081b6078b63d4b22fb0b2d4b5451bca6bcc9ec349df81c1e8a107373d0e8286f2a06a524ac40ccd97cc7bbb898e0f82409401eba78c543e415a408712291390e255efe09c536a8f638c6773fe71ee196b0e4af52df1cbd3e4a139d288b887488d13a2dd231b004d0dfef828a66558f8f9eabcf95c5af7c9533e1077d35f89d8e82b120e3ea949a8a418267c1c23349523e6e6891d8327d0ccb4c95200e2c1a9408b1863e7b28bd5f8f8b673741eb53a8873e5249480715de0be8e317e5959c73426ed3917aba6872b83375ce697b17d1d05713373a075ccbe74b56d90add231b003f8eab831b748c6c00fe3aae0c6dd231b004435bd5feb748c6c0110d6f57fadd231b004435bd5feb748c6c00f5767016a10c45b075ba4636007abb380b508622d83add231b003d5d9c05a843116c1d6e918d801cb13ed763428870deb748c6c00e589f6bb1a144386f5ba46360072c4fb5d8d0a21c37add231b003a437a8705e7abafba9c3b162fedd231b003a437a8705e7abafba9c3b162fedd231b003a437a8705e7abafba9c3b162fedd231b00385a54fd555b4b1d769b4c95ed93bcc30b95ba46360070b4a9faaab6963aed36992bdb277986172b748c6c00e16953f5556d2c75da6d3257b64ef30c2e56e918d80219657967b422219af54d8d400ca7cbf74bd3a94174628d33e4a6b748c6c010cb2bcb3da1110cd7aa6c6a00653e5fba5e9d4a0ba314699f2535ba46360086595e59ed088866bd5363500329f2fdd2f4ea505d18a34cf929add231b00419be23e06676a1176b78a98be52ec702e0201c13d4048c7d721a7bb912adedd231b00419be23e06676a1176b78a98be52ec702e0201c13d4048c7d721a7bb912adedd231b00419be23e06676a1176b78a98be52ec702e0201c13d4048c7d721a7bb912adedd231b0036c7bcbdb58ba2bfcc9cce343d1291d7f609fd4fd33a430caa8347d7388e2add231b0036c7bcbdb58ba2bfcc9cce343d1291d7f609fd4fd33a430caa8347d7388e2add231b0036c7bcbdb58ba2bfcc9cce343d1291d7f609fd4fd33a430caa8347d7388e2add231b003bca88cbe62c190d7aa11d9650d1e79d6e5a005d6e433d1390a8672e904f74e7bb4f729c040f4593306882b76e918d801de54465f3160c86bd508ecb2868f3ceb72d002eb7219e89c85433974827ba73dda7b94e0207a2c99834415bb748c6c00ef2a232f98b06435ea84765943479e75b9680175b90cf44e42a19cba413dd39eed3dca70103d164cc1a20addba46360065a8291b4b6025c2d54b3a417725ee4fb7344f79cc547e98dd8c0ebce4a639b8e7c3cf33eb3875c6265dc768ba1777d09638381282c24ed55255ef201c4b024cf0e157f811cb2badfd31c576725a44b31c4c32946e2e8dc29016cfa4524d2a80ca52120e594b409514293fda160522e46a08a4facc239488a15d9b748c6c00cb50523696c04b85aa967482ee4bdc9f6e689ef398a8fd31bb181d79c94c7371cf879e67d670eb8c4cbb8ed1742eefa12c70702505849daaa4abde4038960499e1c2aff02396575bfa638aece4b4896638986528dc5d1b85202d9f48a49a550194a4241cb296812a28527fb42c0a45c8d41149f59847291142bb36e918d80196a0a46d2d80970b552ce905dc97b93edcd13de73151fa6376303af39298e6e39f0f3ccface1d71899771da2e85ddf4258e0e04a0b093b554957bc80712c0933c3855fe0472caeb7f4c715d9c96912cc7130ca51b8ba370a405b3e914934aa0329484839652d025450a4ff6858148b91a82293eb308e522285766dd231b0032a7ba5f35ab19d942a508ca3fd2e60def5a2613f3933f1356be0757a72060dbac62ac99de3293d3107645f85cbc9c548b13d36b29609a14eb2ae04b470582504f34abde403895dd0b5c02be5d57625a1d7bd98a4a7114394ac338392987c780c52e166e18a5f569a0148d43054291bf58d0521b3f56ca441d7405ba46360058123569a9f4513ce1221320c8a14471d6e3c88e80186f4452c10cfad292e981b2a022320de5f586c813982cd5a4d0a89d4678a4c3328d71fc60784cd28c7df19d799e8d647b35b4e34aa6f3730844e65862449dcc5fb6b3dc67b34a7efd3a09add231b002c091ab4d4fa289e709109906450a238eb71e447400c37a22960867d694974c0d950111906f2fac36409cc166ad268544ea33c52619946b8fe306b057e264d070370d1dd404b1b41728133895ddad8757c2c4a4f32c49271f6e4151e40b17cec96e918d801624c8ec4a7ae6ea2648461bb9e8498dbfc4f14b68ef9bc0d4a2733bb8d0fe6073a481cc7869bd89b0586905355d8f60275d6835a0cf0a2623986a575f232ccdae4c699caf598db5fec089c744d6863b10843327abdb45f4fd11944ca014d7fa0b748c6c0097296b2d910107e291f38adff7390a085546833d4be4bef8ff5696689b8aa2a37e7b844f92bfe189678bb601214302a8207eb564c2342ba280261e016081312d140b748c6c0097296b2d910107e291f38adff7390a085546833d4be4bef8ff5696689b8aa2a37e7b844f92bfe189678bb601214302a8207eb564c2342ba280261e016081312d140b748c6c0097296b2d910107e291f38adff7390a085546833d4be4bef8ff5696689b8aa2a37e7b844f92bfe189678bb601214302a8207eb564c2342ba280261e016081312d140b748c6c0096b05dcb50f5ec9429f1d55f5438d82469e67d88c1c8be702c841654d27cf2a12a72e84f4ffa414960047b212051ddc220642d56c2342ba280261e016081312d140 i⟩⟩
end Iris71.Geo.Radial
end

/- AtlasVoteEarlier71 -/
section
set_option maxHeartbeats 54000000
set_option maxRecDepth 46000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
open Iris71.Dual.Data
def select880 : ℕ → ℕ := entry 9 0x3d1fcf47f3d1fcf4803d1f8fa7d3b1e8fc7d3e9d8f47e3e9f4ec7a405f900803d1fefe7e3edf4e6733d1fefe7e3edf4e6733d1fefe7e3edf4e6733d1f0fd773ddd4f97b3d1e4f0773b1d4e873391c4f4793c1dcec753a1cce4713d1e4f0773b1d4e873391c4f579bc5deed75ba5cee571b85e8c562bd18ac57a3158af462b158ad57a3158ac56abd18ac50f87de8c562b15aed66a87de8c562b15aed66a87de8f862b15a4d20f87dc0dd6e3718ac56d365aeb90f87c3ee06eb71b8c562b69b2d75c87c3e1f70375b8dc62b15b4d96bae43e1f0fb81badc6e3158ad9613417cbc0f87d9ece6632990c66230980be5e2e83e1f0fb3d9ccc653218cc4613017cbc5d07c3e1f67b3998ca6431988c2602f978ba0f87c3ecf66b2d92c762b0d82bf5eaed721f0f87c7a1f2a07de8c562bd18ac57a3158af463315b4d67a3198ada6b3d18cc56d359e8c663315c8e270b59e8c663315c8e270b59e8c663315cae370b59a2df6f375b8c66336db4d96c35dacd568b7dbcdd6e3198cdb6d365b0d76b355a2df6f375b8c66336db4d96c35dacd55c2dd6ab34e27162af0f87c3e1f0f87c3e1f0fae16eb559a7138b15787c3e1f0f87c3e1f0f87d70b65a2c9389c582b83e1f0f87c3e1f0f87c3eab552a14ca447a89409e0f87c3e1f0f87c3e1f0faad54a8532911ea2502783e1f0f87c3e1f0f87c3eab54a9d4aa3472853e9d0f87c3e1f0f87c3e1f0fa652e9549a451e8d45a250e1f0f87c3e1f0f87c3e1f4ca5d2a9348a3d1a8b44a1c3e1f0f87c3e1f0f87c3e9a4c259289248239188a442183e1f0f87c3e1f0f87c3e540f9a03e1e1907de9007a401e9007a31600f462c01e8c5803d1ee1f0fbd1ee1f0fbd1ee1f0fb518ad36907c3ed462b4da41f0fb518ad36907c3e994923d1aad0f87d0c1f0f87c3e1f4ca491e8d5687c3e860f87c3e1f0fa652490472b43e1f4307c3e1f0f87d32944923d1c9c10219361f0f87c3e1f4ca51248f4727040864d87c3e1f0f87d3294492411c9c10219361f0f87c3e1f42a1104803f1f0f4200f87c3e1f0f87c3e1f0f87d0a8441200fc7c3d0803e1f0f87c3e1f0f87c3e1f42a0d027f3e9ecf2200f87c3e1f0f87c3e1f0f87cf0773a9cce26f369ac40200f87c3e1f0f87c3e1f0f9e0ee75399c4de6d35880401f0f87c3e1f0f87c3e1f3c1d8e872381b8d86a100803e1f0f87c3e1f0f87c3e6833994c6612f974b6592b884401f0f87c3e1f0f87c3e1f0f87cd0673298cc25f2e96cb257108803e1f0f87c3e1f0f87c3e1f0f9a0cc6431180bc5c2d160ac201007c3e1f0f87c3e1f0f87c3e1f2a14ca24f2692c92472290c82211f8803e1f0f87c3e1f0f87c3e1f0f87ca8532893c9a4b2491c8a43208847e200f87c3e1f0f87c3e1f0f87c3e1f2a148a04e2612890462210880211f0803e1f0f87c3e1f0f87c3e1f0f87c783b1c8dc6a33188bc5a2b1489c4a231108040201007c3e1f0f87c3e1f0f87c783b1c8dc6a33188bc5a2b1489c4a231108040201007c3e1f0f87c3e1f0f87c783b1c8dc6a33188bc5a2b1489c4a231108040201007c3e1f0f87c3e1f0f87c783a1c0d86832180b8582a1409848211088040201007c3e1f0f87c3e1f0f87de8c57a315e8e67a399e8e67a2f9ecf45f3d9e8c07b345a01f68b403ed16807d32ac0f87d32ac0f87d32ac0f87d328e0f87c3e994707c3e1f4ca383e1f0f9e0c0450f87c3e1f3c1808a1f0f87c3e78301683e1f0f87cd04c231a43e1f0f87cd04c231a43e1f0f87cd04c231a43e1f0f87caa4a14084401f0f87caa4a14084401f0f87caa4a14084401f0f87c7a34170a0421f0f87c3e1f0f8f4682e140843e1f0f87c3e1f1e8d05c281087c3e1f0f87c3e1e0e86c32170a84c220f0682c12070381c0e070381c0e00000080a050200804010f07436190b85426110783416090381c0e070381c0e07000000405028100402008783a1b0c85c2a130883c1a0b0481c0e070381c0e07038000002028140802010043c1c0d0602c14090401c0c050200e070381c0e070381c0a05030140a0301800010c85c2a110681c0e070381c0e070381c0e070381c0e070381c0e190b854220d0381c0e070381c0e070381c0e070381c0e070382432170983c16070381c0e070381c0e070381c0e070381c0e070393c9a49229047a391a8c45a29128843a1b2893c9a49229047a391a8c45a29128843a1b2893c9a49229047a391a8c45a29128843a1b2893c9647218fc7637198bc56271187c3a1b28
theorem outside880 : Outside catalog880 1841 100 258 = true := by decide +kernel
theorem verified880 : book880.certified catalog880 1841 100 select880 = true := by decide +kernel
end Iris71.Geo.Radial
end
end
