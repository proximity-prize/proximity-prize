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
       Γ.card ≤ 320000*(2130706433*planeB F+30100)) →
    (3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ 400000*(2130706433*planeB F+30100)) →
    ∃ i < D₁.size, Vote (D₁.item i) E (planeX F) (planeY F) (planeA F) (planeB F) N
def FirstVote := Voting Dual.Data.catalog880 E₁ 935 1403
def SecondVote := Voting Dual.Data.catalog1080 E₂ 1404 5309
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
       Γ.card ≤ 320000*(2130706433*planeB F+30100)) →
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
def numeratorF (x y : ℕ) := 28896*x+59128*y
def numeratorSide (x y s b : ℕ) := 2*s*numeratorF x y+28896*147152*b
def denominatorSide (s : ℕ) := 4*88024*s
theorem fee_num (x y : ℕ) : Plane.fee θ x y = (numeratorF x y:ℚ)/88024 := by
  unfold Plane.fee θ numeratorF
  push_cast
  ring
theorem g_num (n d x y : ℕ) :
    floorG ((n:ℚ)/d) x y = (↑(n*numeratorF x y):ℚ)/↑(d*88024) := by
  rw [floorG,fee_num,div_mul_div_comm]
  push_cast
  rfl
theorem h_num (n d x y k : ℕ) :
    floorH ((n:ℚ)/d) x y k =
      (↑(n*numeratorSide x y 198008 k):ℚ)/↑(d*denominatorSide 198008) := by
  unfold floorH floorG Plane.fee Plane.a θ B numeratorSide numeratorF denominatorSide
  push_cast
  ring
theorem j_num (n d x y a : ℕ) :
    floorJ ((n:ℚ)/d) x y a =
      (↑(n*numeratorSide x y 2816008 a):ℚ)/↑(d*denominatorSide 2816008) := by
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
  entryOK r.G r.g u.rate (n*numeratorF u.x u.y) (d*88024) &&
  entryOK r.H r.h u.rate (n*numeratorSide u.x u.y 198008 u.bl) (d*denominatorSide 198008) &&
  entryOK r.J r.j u.rate (n*numeratorSide u.x u.y 2816008 u.al) (d*denominatorSide 2816008) &&
  (decide (r.z = 0) ||
    (decide (numeratorF u.x u.y ≤ 6*88024) &&
      entryOK 0 r.z u.rate (198008*numeratorF u.x u.y) (88024*88024)))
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
    entry 35 0x16e918d802011b69d55ba46360094b3b8f656e918d8020f715745dba4636008263297d56e918d80204bdad773e51562c97843d03a4e86fbfb6edd231b004a20df148903fa796718571973e20b0abeedba46360083e0008750091174f9f47d93423ce5988abb748c6c01054c1f6a5fd3bdee93e72258f8799fa89dd6e918d801f48eef3d3caf8df1175c719512e406e7171b96d07e2b6758167c691a487316e918d8023b8da9a145b134791880775f4508a2fc802031723ea4024087637cd8b8a1d6e918d801fd7aab84be44280c679a94c82ced50e4e15cee9e94339df2ea5a70d7b3c1b6e918d80201196653bebaed8c37a9aee6aaf042ff22dd4c9b68bb9b8e832070c9a118d6e918d801da38aba439ba79d8870558ca94da3bf8b29a7347730b360749666360a87a0c48e80f0d7b6150aadba46360087e0ffc8b09faca122084b27413f6f3404c7bd2d20eaf20891581d66c9a3d3ab4b708a72899c0616e918d801e8ca7a3e3bcec873974ffd91c8e54d223c1c06d9185b6e54315f6b18788ced6804f89da33e890f5ba46360089c06dd30f5ed360b1e18adb2ebae77bfbf73776a8fce1e12ef01b9a54c0035eb6aa1e6beb6ca3acfd1a3b02dd231b0041e1fc43a7f4140bef6e918d801cf202edbb808db247b748c6c00e91019745c30f2df4dba46360080a39ddbcf99f6c831e34d8a3f3a9c66f02b748c6c00e34804e29b9096bba3581c505d67d8242bf6e918d801c8eca1e0376ebf0886b949c416d0e7b3f5edd231b004022862937cd18378af2a665e7dd7f3b99c395f999a86f55a7434d7eceb676dd231b0038a68a99a6e764e63ad71ff4e1da3426406b31635f5c6382b7a52c156b183edd231b0040ab9f6906f07d750ed87db43ada5cd75703350a039063faaf84ac2abe0892dd231b004117c38aa7dbce5e00f30b0374db11398b5b4b2916116564b0aa4c588e59397e8c722caefbdb1115b3b5aed8b10e9347156e14591dba4636008badde0e10e6c7ea520bb97bb4ba912fa76724226da6dc4f6936dae185877b42c987bd66b5e8c2cc8363bfad8566786eaf52d2597b748c6c0103e787ca5f7daf1d6bd38940806d9227b4cd5c2f1cd19c1c5eea32611869e61f533ce0c10c14a117907c68eadfe3e97b59985b5f96e918d8020b4a6d813f4f43b697ae7d63b4dc36a54c1ada007ca3429636e365f8b1808c6aa50a0d83cea4d3af3fc78af5c447eff8b3c662672dd231b0042b1c71c17a5443abaebf630425c82a0ab9b737b74056201e2416bf6fc54dd734272ce2d4495209582306dc8aae0679314f30454828c305fc74f24a0be96e918d8023b005c45c1a13d58d7f11347b4f65d2a225df0e9962b540c262368388cff0ca89c39458b32b4513049158515dd38c0f8b91a5a69d68eaadb02bfa771e9b748c6c010ac71c705eb31934fbb757cba0736aee516e0dbf01b58feed08eb104a00a45f426cd2cba94abb9d6cbe8ec82c775a36357c30dad6abc3336f14f735dd15ba4636008610b8700f681c5dc9de77926bb9fe2b7787104539dcc90f906698a2db7082fe5e7b195ddc6efdeb783ac0356558cd1fac26cf76956698ae62a8c990b2add231b0024af21c32b748c6c0087e9922e6dd231b002d1282bf456a3b1c8d6e918d8017bb6691eadbe32e75b748c6c00baaad15e967bac5725ba4636005a16d201aae653a715506b7c1d289c43a5eb748c6c00bdbe5ae796f4ca6a72c67a3da155c6ac7716e918d8017512e0f5ad3f633a557854e180a90e5d1cadd231b002de2a2526593415486ad4e177214f9b58d128b0a7c0e4eaa715d0985800a6edd231b00304d4090b5de9cfcb4b681652bd62559563aaf759733534851ec8a14ed4362dd231b002f60d38915c57e6f4eb36bcb7b15d341814aa57b50a35246d9c7e9f5ae7f8add231b0038066a33f6b6d8d0dcd07880b659282695c2cd3d0baa575e52baea8074b115474b4070a7b7ed6244d0a6f2969576ade0921b5efe6230fe073bb748c6c00ea3ee2d0dc1a5c118b68b92970698f60a68bcc6eb8fd7006d1b3ac3f9a07c562ff9edea7c821aa54657f66f2794e90964cbea9da49506a6f56dd231b00394b117416e3dcf634d62f3374d9f1392a4ae67c22b85a73a48b8ae6cc7f5154961b0a297009491509b910229cca97b8d30c21c3da5131530db748c6c0110aa89949f6bc83e9bc25e08f36e7f6427ed5a3a0b719dc3373cb22eb934c5904f35feadce1251d538c2be4a96268bbb50ad15a749d15d1cc13172fc2ba529e29954823ed72f6e918d80201ffc688bb43f0866717303084d06a9f33993c2d30c30f71111a5f34fe9c8a9415f19d4b1c9c92286dd33014efc7e4289a47cfd192cf461c424b7cd45a477df77328b8bc6cdadd231b00408463efc770231798e3f9df731a25a1da2b2b17b367625e696acbf4c58c7153d7ab53298b436d3512c9c62c9ea6c7cf935f31f7325ce62e5249ab9d7d08fcc62411181813e95ba46360082c771fe8f8e4c2cf9cb344efeb718d33dc657d437d2c46e0b4e97d56d6812e6bf537b527affcbaa1588bf993b32c66b2686ab0144b2d9d39492a98a4611e0b36ffa2daff71744053c2f36e918d801edcf626bbac93ddb96c75965d0d0a65a53d8054d12c2eabe09235ac8f586ab0d3352013ada4509a690b75fc4b9bf0b2693e03854521a868432362fd3fb45492fc708797dacc509179b0a5ba4636007c115aafcebade99c9b3d1a4b0b467f23a560735aa10bb42721916c44fdb9ac71d8ee94f171da129b0575ae92f6c3be0252bdb71548b455e4e8e6a33495165cfb712210bac9d42a2e89b36e918d80201eecb5a3b4d3bb77713a7f870d1a5341fd937bc7102e83bf5a65a625f08eb003a2571575928f7a62ec50cc4adf85d6292b24c1c91efff3e3231a85d6e44b394e9a866db6d21068ef908a016839c7b748c6c00f38d19c01c19397a5358dc9437636a744c6bfb19eb1d624903562b1c9af15541f2800aa4b5d324126341e79240e8bd8c46c68edf48afe7b081108ae0f921779b25d41bb815f680dcdfec0fd602ed35ba463600849090866f3df51e59c3ca6e7735d8528f563e4ce59ec0ab00501643c4d7b2b463791b54721b090a5615627927881c4ca43adf2594731725ec8baf29b9511fbcae7a19690ee942019a680817dadd70fe47bd665ba4636003e4b3ffeb6e918d800e387163e5ba46360074b2474a266f09640edd231b0037b719c37b748c6c00e66b0d2eedd231b0039618357db748c6c009cb630149a6ebb6af5ba46360050a280f00da561feeedd231b002851407806d2b0ff776e918d80196a6854728353363d33e33736d6e918d801a3a78163298160c70358293d7f6e918d801a3a78163298160c7035b1f7c116e918d8019142ee182bd7d708952664362499f7b5ed4c6027650dba463600674305668b4f48548d54ea852ca7e9297163339f07ed6e918d8019c2c976aad3d21523556c48c36a059944dcce0b0810dba46360065eccfb4cc0ebcc7d56348f5c72dc4f6c534af82b04e904b335312d26b292a15378c2e41d44d8d288af80914c6e61bf817fa234d3b748c6c00d0d529af98c249dfd2d99560905e05dafa29a502370929b60a82a6ee1644844c741c788828bdc351c1eb4dd99ca589d631c732f936e918d8019fd05abeb14dea5175acdc6c02bba5f65d533f002fe2536c15054ddc2c8908a28b276d118d63ff23bf9ada333faa8b6c6452c95d2dd231b00331433b3f5e9555f34b3794501d4b6ceea02ae248460466adeaea9143faab91cb9e7a19f99e756c3ffda5c80638a8073cc130ab7b1768a53b6b748c6c00d16aa760184a9f05cae11ab601551407710b09be8c7d2298179ca578f28aa49cb1f194830dcd3f50971297519ddb2d5c322219bee61438ef22dd231b0034002d45b60bcd8d22b77ace581538dc0f9ac26fa31f48a605e7296914778d28798c05a0fb9761d431801a3a6874b5b34cb7e5be118ad3a463b748c6c00f6491058dc5b37c6d344a92d4b60d13e32ab3cd6d205580e2d9927d86d2724cbc374d68d6c8fd1512c68562a1604c6ec46e194c827ed0e96b0fe2c9374a1a200c4d3135625be5fdac80c6dd231b003c2a2c3376ed7aa4fecc649ce4d7b2f4b35ac1aae105543a781969cbb0d8052e656a5122e5cda8b43d005c6084488d2d9196ef60c1f8720b583f8b24dd2870a64db8c62cfd8918308b9fdb748c6c00f13454871bbbc11f5b341266ac5f0f7b82ab09b9cfd551f587b2a73e575694bdad60f08bdad2bbd104d70642125eab1b4691de76e7e90b0dd0fecc906021df2bc1231b782a9a60fce525edd231b003cbc43a736ff11fc4ecedee11157dd94a682c618fe1d52b48e3ca9f1b11d29286c8c1223ef5924342765e3f881b437a7d1022689922062f0113d6322f967eb7e9068c6ddb5c31863f64e12fcad2c676e918d801daca2ef1b6b4811bf6518933aabaf04a7e95b95282ea892f1cd14e0ec238e91f9de5b91ba66a67a0dd3aaf140601a32a8790bd84d10b61b381edd505664010e68fe64e3c5d70c6706811986872b0cb748c6c00edd48c84db64b5e4b329f0a0d95dc3572f2ae550e53945a156c1272972ea7491bbcba28e9c12fb908097c20204862b1e43fff18a688cafd878f7dd69b5a03169734329d401ba638f4dae8c4153e025ba4636008271cd0d4ed63a8ae1b603ff8ab2685a2fb5d4eba7e8ad47dafcd43920b1ca5dcfb1b549498f9e689324ef850cb95bd89f658955d3df0bda3a7893ee71cee5ce3b69aae7e02e3b6e8b33279a98313cc7f3519a18a8dbe0b30a8118266017b8ccadd231b003fc17386d73fb4bd46d602d46118ad7ad3a2dae840d554d9278309f0e4c0ad29cba55724178438843d1f5352851838234f941c8fd9ed980c6f3c672e30e77dc08180d7d460909e370a0ee3e305eb66669d54fd0cb551d9e192ead5b4320461a376e918d801ff1998a5ba22aa51e6b221313ec5eed26296df0567a2a79e9b9f4f7512916956a932f521448d5da1fa8fa1542b4584bc7cf06e904f7910edd1e493a8483c29853886c2dfb4e0f29a8b561f321f4093377fb7cc65fa6c1c8ca72fe02991a1ca75b748c6c00ff3355f55cfb4c46534746402661755e3d4b381ed4d94c6a72ba26e0d6557494b207ee89fafe8890c29d6999f9a828d23e56d0c6475be12c00e74234249cb828afc393b2ad8867475c2a8cce3c7351968091d8327972d50642ed004cc75b350718c44567a31441987e62187be3add231b003e51b2f0571479d62ccd6bfeba97cf08d092bdadfdfa518884cae989446dcd2034499fa1fa05dbd424a737747d3d93bbcf86da2941d60eed173a2281b947428b5ed0e92df3819a598468a34757bee268a7012c0d0a82d6e9a06b48fd33f9815ea67e05eff4cfbc67bb99f2d6fd3b748c6c00f9a07d3a9c5c52bed337e818225f93a34b8b00e7af454721aae3a63476a63484f670f08827f68210a328abd1f775221d3e3b73f4475e794dc8e9b026549d1e75fc03a8951c3a69e24f2b8d29c4c0d1a457f74d345b294d86866ccfccd0af99189a0d4e4243429dca70685fa24a6dd231b0042505170a775bc5544d8b61dc218a7fb75aad17987b55382a76be9a8c9531520782845a1cad0d383f35cbfb6787064b6ceb8470121bbc88152373bb62e6690e9f654d172d46f1a3e716cd34f6eda7e5fe0d7be8bf6d883097e8b6c532fbc37b745f69fd32cbf21606b97ecca1062ff09a792603bb0d7edd231b00436d44c0979ae4be5cdce2dc3a99215a3bfae0a7a6cc556d941b29e17566c5270e3a1c22afa44f9410e10a287c17fe014f398c0de1cc2786bf397e06bee6d9182668db56a7631b911d8ed37d99be44654d84b84caaa1501995d06f6632bf2656065a39f274cc0397919997c684d3364d282c676464a16dd231b00426c058a377d4cfdd2d91d20b1d8c01c2e0ad43a281253fe007a49bbddf41522afd43a222ce251d4051285fa7af2f4a24f1c948e01ca71db3e397e06bee6e2fb6898dcf973aa1bf99fe4239180179e6820c97a8d0ada4e19a3654a5834b9d861c69ff74b44d584517e1aed82e9136452db306dc27482edd231b00429635525780a5b168d929f37458bc4a897ad6d5ba2a53d1b949a9bfc2144123ebdf062245815044071ca3e67b793e41cf27b33981cf8c945539b09ec366e7cd90b0deb37ac99c1c1d3c7394108ca068576033cd16078e49a53cc3e634ede61f26a5aad928d689b48d1b002dd6e3614d2eaa6cf7bf22add231b001cabc2c52b748c6c0072af0b14add231b00376bc5c66b748c6c00e0df66d6add231b003853c22deb748c6c006ebaa83edacc809fd5ba463600375d541f6d9e734102dd231b001baeaa0fb6d29b01c56e918d801744517dcaa4babe2eb748c6c00bccb6fb8557331fdddba4636005ec691a3eaca451c16dd231b002f25c0a424c9d3694a7fb80368add231b002fbabe4f84dde8b12e81cb5d0d2dd231b002febe90fc4e54ed92482d7093f6dd231b002441ca5bf457fe28767eb186d1101a0e6ec5ba4636004944ae6e28cfc3c0c501836a9b20ba5e58ab748c6c0092eb5aa011baecd04a072f237d421e52c636e918d80162b8a9892a03d3c9e4537e88f888115626cff98d39ea1093fce4b748c6c00b321d32295393d3e9230870641452602f5a81e35cffd0d2ec3dcdba4636005990e9914aa1f3c3b11961e98022d9ce24841baca67c887bc9922dd231b002ba26975c5316a08ca93eb21e08f685cdf19a31f5f063b04b55b25c8792ca2dd231b002c11249a853f01a26495bbc9dc4fa8b91741aad205a63c39a839a5e94c4c92dd231b002bf49f11053f01a264965b5e0e8fd0e33e21aff3ca113d313035c606c2dce6dd231b002c9a3030947a83ab167e5f24db8f0eee08099d01497936093c6be6550e1162dd231b002d0e7515d4888da3c68030482a0f5dc1c479a643aa4b375e7003868029ac36dd231b002cf80b4634888da3c680f8c5ba0f94d74511ade5460c38b55a8a06ababef2add231b002aa353f9150685c89c82a6606c0e6636acc198ac838c3187013bc5ccd86e34ba5cb7b2967bb39291d9cfdf076e918d8015841ebd0289cfbe454221308d874da99c5cd095bbd9195ee7c442f8b242465fe0b748cb976728c8f45e3062b748c6c00abbf1b3c944e7df22a121132f03acab40e069926b8f8cf6e822b987c7d85e319220b566044c6a587eef2f4d5ba46360056d2355da9b72676d51bfaf0dba08533d9d3b5d1fd5a6d2bd4b60cc1ff22517f1f42d62d1d5418255ab5bc78a2f2df0e13a3f9687270533c6a4c3e273ac9c476cb393097ee9e26e5ca2724f228c82ca278b83112884f34c25323ce124aa7e2f7c9582431192beaca8a25480e37a4a46841c4951c0e3192975fda3b748c6c00af00c1eb539547c8523c64e051418c615a677a30bf58dc710ece99c34ee5c305a4af2a5b443076cad4df5ef94a35c38c27caa23fc4f5acd55c9b55dffa93ef66c8726edca5184fae1c474a2ea25c994f08aac3263746e4e4cd7882bc9a3a532d135f8601f26dce276a4d6e44e9c9a43afec136c6ddc026bfea03f6e918d8015bef349926ef37e0746febc36e8256c48a4ede55e829b65aa68c3339bbe346027a69e4b5d920961594fc7d2291f760b04f70e72909eb59aab937cdd1b828171b68e4e944b904a1fa672f94cc766602afe334724edf6572c9ed8493f93fe6415228405d89a5106b9c10a1fb4699943cc31aa28e61a8e651db1c16add231b002b83fdfa54de935aaa8e514dc6104c1a6361dd1b9c3b36cf22c40667b278d8c05aa60896bc781882b41357e4526d2f1f09f00e86513e15b9c72708cd64a50657ac249d53b19e9444e8b9a29b5ae9da5639fa2649e17167b93eab83092815234e85021c215ca0b8594614475d28d28b2d5d1651b02ac38a3f63bf9dba4636004c635cb068a245cbe0fb985a099cdab41ba34b44313c611006d40b5d95f0e15262d8632c530a01261e20c384c3916c7c1b3cae3af309c06ade5ba94f0dcbe3f8e7c189e38de332f0398ac694e2fc10d95854be1c04b2c8239e1af1967690fc652dd231b0025e75c3c8448bc71fa7cd763d6ce51474459a19e3b743028b21985a3ac72f4a83ad8e91614665be30f1061c263085033ce26f6cfc19d52da4631319bb4a67148bfc4d72a29df9c0e14a343a5fbf97c797734824fc38c366a0c83634c43b4bbd6f6e918d8013221c6912249638183e72bcff672920a4ecd1492e29981db37962d20e28b2544d729b8b0af6e9e987727e0731a6654667187a1c30cf59909a18b22428533b9488946be155c0ce12e86511d4d22d553cec4a10e7ecfc248105dda3e321a5c4883b748c6c00839b9bfd8eeb10e409b2ec3d4e31a925a8e5ab91b514a78c06739382887ec24c1d1bfc456a3a730853f1b4d10197effa1c9db71682342ba28028a3d8ec81451ef49b748c6c00849e98df4f07c3b0b1b6441cff320adf8be5b6ba36d8a91c797813b2183ed251b6d2704633ad59486bc0af91047ba2441cfd4674c2342ba28028a3d8ec81451ef49b748c6c0083dd529a0ef205eed9b3c566c731c1f17b65ae667e20a82d2e7e93960426e24e6869d045cff85bc85ff7fa9103fde2ad1ce1da8882342ba28028a3d8ec81451ef49b748c6c0083f2e2d0cef692e249b4c446ed31df1a4ba5b1b8d4f8a855655c9397915d524faaf2c445f8c4d8c8650303d9041872831cf3afed82342ba28028a3d8ec81451ef49 i⟩⟩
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
def select880 : ℕ → ℕ := entry 9 0x3819ee07d381ace06c3819ecf67b35c0f97bbd5e6e06d361acd4703e1ecf4793816cb65b33d9a170bb81e2f0773b1d4e872b81c4ef76badcee772381c4ef76badd2e671b816cb667b3d9e180b85c2ee06f371b4d86b351a4d167b81badb6cb5daad3683419ce16fb75b6d96bb55a6d068335c0cf67b802e177005c2ee068b3d9ece7005c2e170bb802e170b85dc0d66a3459ecf67335c0b55a85c2e170b85dc0e25a85c2e170b85d98b85b2d960ae0b85c2e170b85c2ecc65b258eb65ab1586c20c05c2e176632990c65aad588170b85c2e170bb3194c8632d56ac40b85c2e170b85d7ebd5c2d96cb5570602e170b85c2e170bafd7cbc5d2e16cb4592c15cad0b85c2e175faf576b95bad566b10b85c2e170b85c2ebf5eaed72b75aacd62af0b85c2e170b85c6e172585dc000003802e177005c00e00b80000007005c2e170bb802e170b801c0170b85c2e0000001c0170b85c2e170b85dc0170b85c2e170b80180853f9f42e170b85c2e170000000006026130b25085c2e170b85c2e170000180a65aacd62170b85c2e170b85c0000562ad52a74c29546a10b85c2e170b85c2e170bab154a85321d0aa25005c2e170b85c2e170000158aa542992ea4512802e170b85c2e170b800009f4f271349842a5928920b85c2e170b85c2e170ba7d3a9b4ca5d08954985c2e170b85c2e170b85c2e9f4ea6d32974225526910b85c2e170b85c2e170ba3d1a8b44a1d0a83409fcfa170b85c2e170b85c2e1747a3114884321104803f1f02e170b85c2e170b85c2e904723114884321104803f1f02e170b85c2e170b85c2e4b0b9842e162605dc0177005dc017700002ee00005dc0000bb802e00003802e17003802e17003042e170b85c00c13e85c2e170030562170b85c008f3f8642e170b85c2e0000000000047a0c32170b85c2e170000000000023d08190b85c2e170b8000000000011e843f8642e170b85c2e0000000000047a1506190b8602e170b8000000000011e86420642e190b85c2e000b80000003d9e8f0763a1c8e0170b85c2e170b85c2e1700000f6793b9d4e6710c85c2e170b85c2e170b85c00003d9e4ee75399c432170b85c2e170b85c2e1700000de6e361a8d066321882e170b85c2e170b85c0000001bcda6b3499cca630c85c2e170b85c2e170b8000000379b4d66933994c6190b85c2e170b85c2e1700000006130178b85a2c158a851278642e170b85c2e170b85c000000000c25f2e96cb2572a94ca04e0b85c2e170b85c2e170b800000000184be5d2d964ae55291409c190b85c2e170b85c2e170b800000025928904622108803e1e0e872190c85c2e170b85c2e170b85c2e170b85c96492391486411f8f4761c1c06432170b85c2e170b85c2e170b85c2e17259248e45219047e3d1d87070190c85c2e170b85c2e170b85c2e170b85c6c34190c05a2b1409848221007038190c85c2e170b85c2e170b85c2e170b85c6c35198c45e2c1509c4a231087c3a1a0d06030190c85c2e170b85c2e170b85c6c34190c05c2b14898482210078381a0d06432190c85c2e170b85c2e170b8606c34190c05a2b14098482210078381b0d06432190c85c2e170b85c2e170b85dc00070001c01770061c0cd700019ae000335c00066b002e176005c2ec00b85d1e170b8011e7c0b8011e7e0b8011e170b800008f0b85c00174785c2e000b9bc38190b85c2e173787032170b85c2e6f0e0642e170b85cc2200e85c2e000b800c2220f0602e000b800c2220f0642e000b8009a240d85c2e170b8009a240e05c2e170b85c9a240e05c2e170b85c6e26120702e170b85c2e00000dc4c240e05c2e170b85c2e001b898481c0b85c2e170b85c00160a048200e0602810060200400000000000000000000000000000000000000000b054261107834160903814060100000000000000000100000000000000000000058281208038180a040180802008000000000000001008000000000000000000002c14090401c0c050200c04010040000000000000008040000000000000000000101803fdf8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f203007f3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7ec0600fe7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc8e46a31168a44a210e8642a11068240e051d8e46e33178ac4e230f86c2e130782c0e051d8e46a31168a44a210e8642a11068240e051d8e46a31168a44a210e8642a11068240e051d
theorem outside880 : Outside catalog880 17215 1000 251 = true := by decide +kernel
theorem verified880 : book880.certified catalog880 17215 1000 select880 = true := by decide +kernel
end Iris71.Geo.Radial
end
end
