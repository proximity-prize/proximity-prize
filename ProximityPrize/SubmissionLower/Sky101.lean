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
  have ha : planeA F ≤ 8800 := by exact_mod_cast b.seedA
  have hb := b.seedB
  have hi := q.axisI
  rw [Entry.I,Dual.B] at hi
  have hi' := mul_le_mul_of_nonneg_right he b.front
  have hg := q.axisG
  have hg' := mul_le_mul_of_nonneg_right he (degreeG_nn q.parent)
  obtain ⟨G,j⟩ := Slope.represent l.lift l.proportional p q.labels
  obtain ⟨_,_,_,_,_,u,_⟩ := q.packet.input q.tuning.low q.tuning.high
  have hn := q.number
  have ha' := j.first.trans_lt (ha.trans_lt (show 8800 < p7000 by decide))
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
    1 ≤ planeA F → 1 ≤ planeB F → planeA F ≤ 8600 → planeB F ≤ 2000 →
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
    1 ≤ planeA F → 1 ≤ planeB F → planeA F ≤ 8800 → planeB F ≤ 2000 →
    0 ≤ N → N ≤ 187 → N*Census.scale ≤ Γ.card →
    (planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 300000*(2130706433*planeB F+30100)) →
    (3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ 400000*(2130706433*planeB F+30100)) →
    ∃ i < D₁.size, Vote (D₁.item i) E (planeX F) (planeY F) (planeA F) (planeB F) N
def FirstVote := Voting Dual.Data.catalog880 E₁ 891 1154
def SecondVote := Voting Dual.Data.catalog1080 E₂ 1155 5310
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
    0 ≤ N → N ≤ 187 → N*Census.scale ≤ Γ.card →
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
  a1 : a ≤ 8800
  k0 : 1 ≤ k
  k1 : k ≤ 2000
def Ticket.nextTo (u v : Ticket) : Bool :=
  decide ((u.y = v.y ∧ u.x = v.x ∧ u.al = v.al ∧ u.ah = v.ah ∧ v.bl = u.bh+1) ∨
    (u.bh = 2000 ∧ v.bl = 1 ∧
      ((u.y = v.y ∧ u.x = v.x ∧ v.al = u.ah+1) ∨
       (u.ah = 8800 ∧ v.al = 1 ∧
         ((u.y = v.y ∧ v.x = u.x+1) ∨
          (u.x+2*u.y = 18 ∧ v.y = u.y+1 ∧ v.x = firstColumn v.y))))))
def Ticket.beginAt (u : Ticket) : Bool :=
  decide (u.y = 1 ∧ u.x = 4 ∧ u.al = 1 ∧ u.bl = 1)
def Ticket.endAt (u : Ticket) : Bool :=
  decide (u.y = 5 ∧ u.x+2*u.y = 18 ∧ u.ah = 8800 ∧ u.bh = 2000)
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
def numeratorF (x y : ℕ) := 3612*x+7391*y
def numeratorSide (x y s b : ℕ) := 2*s*numeratorF x y+3612*18394*b
def denominatorSide (s : ℕ) := 4*11003*s
theorem fee_num (x y : ℕ) : Plane.fee θ x y = (numeratorF x y:ℚ)/11003 := by
  unfold Plane.fee θ numeratorF
  push_cast
  ring
theorem g_num (n d x y : ℕ) :
    floorG ((n:ℚ)/d) x y = (↑(n*numeratorF x y):ℚ)/↑(d*11003) := by
  rw [floorG,fee_num,div_mul_div_comm]
  push_cast
  rfl
theorem h_num (n d x y k : ℕ) :
    floorH ((n:ℚ)/d) x y k =
      (↑(n*numeratorSide x y 24751 k):ℚ)/↑(d*denominatorSide 24751) := by
  unfold floorH floorG Plane.fee Plane.a θ B numeratorSide numeratorF denominatorSide
  push_cast
  ring
theorem j_num (n d x y a : ℕ) :
    floorJ ((n:ℚ)/d) x y a =
      (↑(n*numeratorSide x y 352001 a):ℚ)/↑(d*denominatorSide 352001) := by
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
  entryOK r.G r.g u.rate (n*numeratorF u.x u.y) (d*11003) &&
  entryOK r.H r.h u.rate (n*numeratorSide u.x u.y 24751 u.bl) (d*denominatorSide 24751) &&
  entryOK r.J r.j u.rate (n*numeratorSide u.x u.y 352001 u.al) (d*denominatorSide 352001) &&
  (decide (r.z = 0) ||
    (decide (numeratorF u.x u.y ≤ 6*11003) &&
      entryOK 0 r.z u.rate (24751*numeratorF u.x u.y) (11003*11003)))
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
def guardRow : Ticket := ⟨6,6,0,0,0,0,18700000000⟩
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
    (he : 19 ≤ x+2*y ∨ 6 ≤ y) (hxy : y ≤ x) (hn : N ≤ 187) (hy : 1 ≤ y) :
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
  ⟨748, fun i => ⟨
    entry 5 0x4210839ce739ce739cc6318c6318c6318c6318a5294a5294a5294a5294a5294aa5294a525294a5294a5284210842108421084210739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c52908c6316b5ad6a5294a529494a5294a5294a5294a108421084210842108421084210842108421084210739ce739ce739ce739ce739ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6318c6318c6318c6318c6318a5210631b9cd6b58c6316b5ad6b5294a5294a5294a525294a5294a5294a52842108421084210842108421084210842108421084210739ce739ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a4210842108421084210842108421084210842108421084210842108421084210842109083dee739ad6b18c62d6b5ad4a5294a525294a5294a1084210841ce739ce739ce7318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52108421084210842108421084210842108421084 i,
    entry 3 0xb6db6db6db6db6db6db6db6db6db6db6db6db6c9249249249249249249249249249249249249249249249249249249249249249249236db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db692492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492491249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249 i,
    entry 5 0xad421ad6b5a8421086b5ad6b5ad42108421086b5ad6b5ad6b5084210842108435ad4210d6b5ad42108435ad6b5ad6a10842108435ad6b5ad6b5ad6b50842108421084210d6b5ad6b5ad6b5ad6b50842108421084210842108421084210842108421084210842108421084210d6b5ad6b5ad6b5ad6b5ad42108421084210842108435ad6b5ad6b5ad6b5ad6b5a842108421084210842108435ad6b5ad6b5ad6b5ad6b5ad4210842108421084210842108421084210842108421084210842108421084210842108421084210842108435ad6b5ad6b5ad6b5ad6b5a842108421084210842108435ad6b5ad6b5ad6b5ad6b5ad421084210842108421084210d6b5ad6b5ad6b5ad6b5ad6b5ad6b5084210842108421084210842108435ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a8421084210842108421084210842108435ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6a10842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a8421084210842108421084210842108421086b5ad6b5ad6b5ad6b5ad6b5ad6b5a84210842108421084210842108421ad6b5ad6b5ad6b5ad6b508421084210842108421 i,
    entry 14 0x89822600050014898226089822608980014005001400500148982260898226089822608982260005001400500140050014005001489822608982260898226089822608982260005001400500140050014005001400500140052260898226000500140052260898226089822600050014005001400522608982260898226089822608980014005001400500140050014005226089822608982260898226089822608982260898226000500140050014005001400500140050014005001400522608982260898226089822608982260898226089822608982260005001400500140050014005001400500140050014005001400522608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260005001400500140050014005001400500140050014005001400500140052260898226089822608982260898226089822608982260898226089822608980014005001400500140050014005001400500140050014005001400500140052260898226089822608982260898226089822608982260898226089822608982260005001400500140050014005001400500140050014005001400500140050014005001489822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089800140050014005001400500140050014005001400500140050014005001400522608982260898226089822608982260898226089822608982260898226089822600050014005001400500140050014005001400500140050014005001400500140052260898226089822608982260898226089822608982260898226089822608982260898226089822600050014005001400500140050014005001400500140050014005001400500140050014005001400522608982260898226089822608982260898226089822608982260898226089822608982260898226089822608980014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608980014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400522608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014898226089822608982260898226089822608982260898226089822608982260898226089822608980014005001400500140050014005001400500140050014005001400500140050014005001400500148982260898226089822608982260898226089822608982260898226000500140050014005001400500140050014005001400500140050014 i,
    entry 8 0x201020105040302010504030201080706050403020108070605040302010a0908070605040302010c0a0908070605040302010302010302010504030201050403020108070605040302010907060504030201100e0c0a090807060504030201100e0c0a0908070605040302011512100e0c0a0908070605040302011512100e0c0a09080706050403020174016c010302010504030201080706050403020112100e0c0a0908070605040302011c181512100e0c0a0908070605040302011c181512100e0c0a090807060504030201201c181512100e0c0a090807060504030201201c181512100e0c0a09080706050403020125201c181512100e0c0a0908070605040302012b25201c181512100e0c0a09080706050403020163015a01b85201030105030108040201110b07040201201c1815100e0c09070503020125201c1815100e0b0806040302013a322b25201c181512100e0c0907050302013a322b25201c181512100e0c090705030201433a322b25201c181512100e0b080604030201433a322b25201c181512100e0b080604030201594d433a322b25201c181512100e0c0a09070504030201594d433a322b25201c181512100e0c0a0907050403020167594d433a322b25201c181512100e0c0a09080706050403020167594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a09080706050403020103010601080601120501230d040127180b0401503d27180b04015c482f1b0f080301603d27180d0703017b603d2719110b070402019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a322b25201f1506019e897767594d433a322b25201f150601 i,
    entry 11 0xfa0007e8001fa001001802003f4002003004007e800700c01402003004007e800700c01402003004007e800901001c0300500800c01001fa002c0480800e0180280400600800fd0004007e8002003f4002003004007e800400600800fd000e0180280400600800fd00100180280400600800fd001e0340580901001c0300500800c01001fa003c0680b0120200380600a01001802003f400a01101e0340580901001c0300500800c01001fa00500880f01a02c0480800e0180280400600800fd00e7f4035fd0004007e800400600800fd000e0180280400600800fd002203c0680b0120200380600a01001802003f400d8170280440780d0160240400700c01402003004007e801b02e0500880f01a02c0480800e0180280400600800fd003e06c0b81402203c0680b0120200380600a01001802003f400f81b02e0500880f01a02c0480800e0180280400600800fd004807c0d8170280440780d0160240400700c01402003004007e802a04807c0d8170280440780d0160240400700c01402003004007e8062fa0167e80b70a3f40017d000800be8007006007e801001401801801fa007c0d81702803c0680b01001802002003f401201f03605c0a00f01a0280380500600800fd00720c41502403e06c0b81402203c0680b01001802002003f401c8310540900f81b02e0500880f01a02c0400600800800fd00840e41882a04807c0d8170280440780d01401c02803004007e80420720c41502403e06c0b81402203c0680a00e01401802003f402c04c0840e41882a04807c0d8170280440780d0160240400600800c01001fa0160260420720c41502403e06c0b81402203c0680b0120200300400600800fd00cc160260420720c41502403e06c0b81402203c0680b0120200380600a01001802003f40330580981081c8310540900f81b02e0500880f01a02c0480800e0180280400600800fd01101d8330580981081c8310540900f81b02e0500880f01a02c0480800e0180280400600800fd01101d8330580981081c8310540900f81b02e0500880f01a02c0480800e0180280400600800fd0005f4002fd000e017e8011009f401100c007f401301701400fe804f0780980b80a007f402d84705c06807007005f402f83c04c05c06006005f403d05f0780980c01001401801801fa0274440760cc160260420720c41502403e06c0b81402203c0680b0120200380600a01001802003f404e8880ec1982c04c0840e41882a04807c0d8170280440780d0160240400700c01402003004007e809d1101d8330580981081c83204c0600800b0120200380600a01001802003f404e8880ec1982c04c0840e4190260300400580901001c0300500800c01001fa0274440760cc160260420720c41502403e0780a005fa0274440760cc160260420720c41502403e0780a005 i,
    entry 35 0x8b536b601007ff71822d4dad80401ffdc608b536b60104dc7ddd5f9eac152bd36fa22c76c32a12516a6d6c02035195263ebd9747f7a1d346f2ed865424a2d4dad804135f903a7f0fd811cf772ee12de17a08c23a83c761d713aec40cdb9ef83362d4dad803fa0a912e7c07be35af21921911d924bb1b39c2f997a70c7e5dd6db9ef83362d4dad803e7414cd77a1d394bceea925d05d248deed38e806be26f13099a2d83938e49a2fa767232ab8aa7d8b536b601123c305c5e7df9ccc3ba4b12ad74a37296ce3ec254cdbd451f98b655c486c6994dfe86ccba0d7618c6e903745a9b5b0083e5f140affdcc40be2d4dad8041f2f8a057fee6205f16a6d6c02020bb7e33e951cf0e79cccaed6ece69def22d4dad80404176fc67d2a39e1cf39995dadd9cd3bde45a9b5b007e52b3742f70dc8481e2f570ff3afd14c7273371f33ee0f283545b604cdb445a9b5b007e52b3742f70dc8481e2f570ff3afd14c7273371f33ee0f283545b604cdb445a9b5b0085ab63aad00db23cf9ee9541b63a94ab2e472cfdb14ecec1d331991822ceb30b323b8d5e67a07d0b7780a8e164dd845eab5b1240c8b536b60105a826b09f6e222a3bc8cd30aa74db155d0e59fb629d97416ce9b1a45b54660c1641cabc8063ea96ef0151c2c9bb08bd56b62481916a6d6c022736993ebeff04e54795b2b244ea1542979c4c06f80b22bfcc8b61d1da5ccbe98397f97331e6aaad24fd11f57c718f54aa8f4d5ad4b1f4b2d281f83f498b536b6010de5d8669edb829fbbb748199672b3d133eddfa6277589ac7649affa511bc5d83dfbc8b627c10c162af907dab1f7919653d601a4ca2d2e2b8d3b5a2a83c5a9b5b00495e4386516a6d6c010fd3245cc5a9b5b00839376c40ff3990ffe2d4dad804018bb53f7cd94533cf2f8c2d79d88dcf73c5a9b5b007e031c7dcf66efc435e1b89edc3ad5922af72e84b388e0553aeddb4cbab0245a9b5b008b3195e830b5a1c97611f41b0bbfea96df7748027b52e50a07bedaa81ba75b3fc58e7065514e17ac560b013d80311c29aeb3de5b35ac6c6ea916a6d6c0229b987f3be4d3f0f4744de6ba2d73710ce199daec61b12e223735e48b2906b4b26eaad61b684a02a7772a93530c420d2a2533d90140214f13280429e26500853c4c9d0f5e9822d4dad804476d2b837b3b8a436e6119b9c1ae6e219c32837138160e2f6318b9d7fdcf1688e8debac36d094054eee5526a618841a544a67b2027f610a8c4fec215189fd842a313a1ebd3045a9b5b0083b39b338f3c95ce35bbc953d1351d9ff1c628149694bc3c4eee569cc959fab8cebe2553a14b77aa37d50651297cedb0252f9db604a5f3b6c094be76d81297cedb0252f9db60491e34dcf16a6d6c020930c5debc47a50e16d688e03cd1891f5cd8a0525a52e61795b0592ef1af8abcf76bed4de00294a8df541944a47b2d88948f65b11291ecb622523d96c44a47b2d88948f65b112478d373c5a9b5b007dfe4695ce616d9031b510c8d23283e2985612de7a9eb2854aacd583d6759298b9394550710e41c8ebd51fad166da091a25b1189944b623132896c4626512d88c4ca25b1189944b623132876974dba2d4dad804542a867b7cb09bd54e310b1dddaf20b8a131d5a97cc5fe5a0d1eb008242995386de06a8ff117aa4f6c437b88cf4b340913071c9b2251a22fb44a3445f6894688bed128d117da251a22fb44a3445f6876974dba2d4dad801f259fff58b536b60071c38b1f22d4dad803a5923a5133784b20716a6d6c01fd2cbbe745a9b5b007c885085af05dbcbfa2d4dad803aae0f8ec6fdbf943ad9c94427e2d4dad803c0cc33ce6548d8fdabb74bab4d62cb25a1ab1918e7c8b536b6010fb3946a5f7177913b9388feb06b5c1dd12c72f263057ccb49672cec28c3954b2d7afca1db224ad3ea5638527d4ac70a4e47a0a2916a6d6c02091a0bd0bb7a330de70fae557ed0ed9eb698910c5842d266161255ea1a0dca305351fd2813a9a0a502753414a04ea6829409d4d05237898cdc5a9b5b0081c168428ea19de151a4a490152fddbea1258c43ffd4a95af7edd380e9d9f262f17de54c5e2fbca95b402e991ea8fc2aa24f5157044732370088e646e0111cc8dc0223991b804374abc4516a6d6c0204006b85ba2d071236885e45eabdeddf951605160afaa0269ceb4d6c68ff89892bfaed31257f5da56d00ba647aa3f0aa8917de8fd1181efbca2303df7944607bef288c0f7de50dd2af1145a9b5b007eea3b146e56f1a6bd9d282e9a2f2ae6e93572a37506a260402153789c007a449d6f33460d7660a8c1aecc151835d982a0dcf786b3ed8578aa7d94162e8fb282c5d1f65058ba3eca0b1747c1662aa62d4dad803f1a2c99b7216a5c64cd5e95e5d7664e50d2b3d589d75092977789aa6a10b1204e7e39a2feed3ab45fdda7568bfbb4ead06e7bc359f652b5e93ebc0d7607d781aec0faf035d81f5e06bb03e0b3155316a6d6c0222e239763cfe81a376eaa4b9fec8d54ca51701c22742a78b9d604ee1e633293bd760dd1d2d4609213b93940408fcf8ac7f797a090fef2f4121f7d52f203bc99f102745b7e690e4b7d4cd1c90795f33920f2be67241e57cce483caf99c50db7308b536b6010ff0970bde54bd3f637057e2f363aec8848b69de0a9d51285bde2725869ab495a538b68d7c40df507e8ebf3a0100ff9d3fb2551367f64aa26cfbea97901de4cf8813a2dbf34872493eaa4e45e7bf39c8bcf7e739179efce722f3df9ce286db9845a9b5b0082d143688e971777cda3ff51e4b060440b258b105020a380ba9152f7e5c452371ce45742bb950fa8047260d8f0f1580e9d862b607396c03a8872d807510e5b00ea21bba9777435d94f12e687ade6e4ce623c7699c1c96e03377da65a66efb4cb4cddf699699bbed32d33383c76f16a6d6c0208844d333a0dc8a96684ea2608c01320c55600b6841a8919c3ed4b4d3ab768cc47169d08e600f91fd5992a03bfeac85e7560b970ce59b3ec59cb367d8b3966cfb166ede88634d7653c4b9a1eb79b93393e23d666fdcfda4cdccc20f99b99841f33733083e66e66107ccce0f1dbc5a9b5b008929856e8f5d37b261bad8d9d33231a9ea65b7ee6650a82217b1135b5d53223e319d57430cf309c7e0b05360ebf845bd1c99987983626b3ffa6b616b4eccc82fb0819905f6103320bec2066417d840b9245e641712e91072e04d69e05bd7bbcacb764c21296e7610662dcec20cc5b9d84198b73b081f45a9b5b00886942ae4f440fb54db7d2261cb1d7177b05ad816e04a6db39ba5336ac01323a1c997c429422fb47d1742ce4ea3a479e9c66d91f335d1e3bc06ad4b2f10cc6d2931998da5263331b4a4c666369498cb9245e641712e91072e04d69e05bd7bbc90b764c21296e7610562dcec20ac5b9d84158b73b081f45a9b5b007ef99573b16a6d6c01d60ef69e45a9b5b007a98b21d2db58aa5b22d4dad802ffbe6e07561c3893516a6d6c0189a3a86e27b3483874e0791f9316a6d6c01c253d7fcaace4b10c49c221f7c913c2f1422d4dad804319c9e9163fe0de3ea205a7c0d176c7e64a20ed9bf643349d1af16a6d6c020c4b6dbfb1ed5e9134d6929a828b66b0a98fa1dfc5e1f3ca282d3dcb22abd16a6d6c019a1471e1a872b29f4430a5795e7ecfa5e5ce3871ebe1c6a6b4653861a83cb16a6d6c01ddcdb9b3ac9ff384e47c0603347a75640cce47136439c6bdefec3350ef5d06660d0270ccc1a04e197c16e6c8b536b600b4303b8854405da6724c91754e431106e747a15419f8de99226719c0c0e582ff6add5459f7b0014a89421cd93d0d241c2594ac0684a12b965c9144f44112289e88224513d10448a27a2089144f44112289e85d20d4246484143ebc6481a8fd7b9017d637e1fefc25023f53dcfe47d6a45318fa96378c1f3bd1afd16a6d6c0167365288a85f298d44956f72a885b840f50f35860909bba0b6333358eb7ca5f9f148c8b36cf7199500546362782876c84af48d1c893d3e8c392289e88224513d10448a27a2089144f44112289e88224513d0ba41a848c908287d78c90351faf7202fac6fc3fdf84a047ea7b9fc8fad48a631f2b148863e77a35fa2d4dad802740d42b146af05b78809be4d18eb0897b69aabc068530bc1d1c65addd2dc8b5bba5b916b774b722d6ee96e45addd2dc8b5bba5b916b774b722d6ee96e45addd2dc8b5bba5b916b774b722d6ee96e45addd2dc8b5bba5b916b774b722d6ee96e516a6d6c01390e52d0a33a3145d4019491be75241d4c4d4a44a89184a5e50d2d6ee96e45addd2dc8b5bba5b916b774b722d6ee96e45addd2dc8b5bba5b916b774b722d6ee96e45addd2dc8b5bba5b916b774b722d6ee96e45addd2dc8b5bba5b916b774b728b536b600864a3ea10f22c0bf79b99655b33254029d85b91ffa74a7c6fe1c938bc22e024ba919e844a0f51108159f2460f6aa5ba71db8cc3ac2342ba280261e016081312d1408b536b60085deb4184f172534b1b84f70dd322a4231a5b41c7ee8a738328d137b5f29624a0b19684468e196c80f815748f5fcfacc1da77b53c2342ba280261e016081312d140 i⟩⟩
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
def select880 : ℕ → ℕ := entry 10 0x4e5444e5444e545511434f1395013e4f53c4e5425013e4f53c4ed2b4e5414fd334c52f4b52b4e5374d5334c52f4b52b4a5274e9384d9344c9304b92c4a92849939515444e545511395013e4f53c4e5404f93d4f1394dd354cd314bd2d4ad394dd354cd314bd2d4ad1a49523485124491f4791d47108419044692448920449124410e4310a421064111b4691845914449104390c42908419044090046d1945d1544d1143d0d42d0941d0540d013fcf1148e214939515444e5404f93d4f1394dd354cd314bd2d4ad1a4691845914449124410e4310a42106410fe3f4fb3e4ea3dcf53cce4390cf33ccf14852148523f8fc3e8f83a8f63d0f2390e433ccf33c5214852148f13c0ee3b0ea35ce8398e433ccf148521485214852148f13bced3ace935ce7394e333ccf148521485214852148e137cdd36cd935cd534cd133ccd32c52148521485214852388e0378dc368d8358d4348d0338cc328521485214852148522e052294522388a14939511394f93c4e5314b52b469144410a419043c4f03b4ec3a8d73a0e433ccf14852148e137cdd36cd935cd5344cf1485214852148c9320c6310c2300be2f05816058164541485214852148c931cc530cc12fcbd2ec5816058164541485214852148b82dcb52ccb12bcad2aca9160581605914c5214852148522e0b62d0b22c0ae2b0aa2a05816058164531485214852148a5290a22809e2709a260962509224058160581645914c521485214852294a32849f2749b26497254932448f16058160591645314852148521488e2348b22487214832047f1f47b1e4781605816059164591505314852148521488e2308a22086210822007e1f07a16877160581605816459150531485214852148761d4731c46f1b46b1a467194631845f1745b164591645915c561545414c5214852148761d0721c06e1b06a1a066190621805e1705a160581605815c561545414c521485214939511394f1394d52b4690c410f135c52148e136cd1148522e0b62c0aa16452148a52849b24c5814c521488c218801e85814c52148751c06a1905e160581505214852144501384c1284811844108400f83c0e8380d8360d8360d8360d4340cc320c4300bc2e0b45113c4d12c4911c4510c410fc3d0ec390dc360d8360d8360d8350d0330c8310c02f0b82d685a06799c669986599465194651946519465194651946519465194651a167d9d66d9965d9565194651946519465194651946519465194651945ad936458f6358b62587615836057f5f57b68da25ad926418e6318a62186611826017e5f17b68da2
theorem outside880 : Outside catalog880 1207 66 326 = true := by decide +kernel
theorem verified880 : book880.certified catalog880 1207 66 select880 = true := by decide +kernel
end Iris71.Geo.Radial
end
end
