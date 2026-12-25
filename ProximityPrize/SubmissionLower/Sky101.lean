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
def FirstVote := Voting Dual.Data.catalog880 E₁ 880 1236
def SecondVote := Voting Dual.Data.catalog1080 E₂ 1237 5310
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
  ⟨997, fun i => ⟨
    entry 5 0x84210841ce739ce739ce739ce7318c6318c6318c6318c6318c6318c6294a5294a5294a5294a5294a5294a5294a5294aa5294a525294a5294a5284210842108421084210739ce739ce739ce739ce739ce739ce739ce739ce739ce739cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c52908c6318c62d6b5ad6b5ad6a5294a5294a5294a529494a5294a5294a5294a5294a5294a5294a528421084210842108421084210842108421084210841ce739ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c62948418c6e739cd6b5ad6b18c6318c62d6b5ad6b5ad6b5a94a5294a5294a5294a5294a5294a529494a5294a5294a5294a5294a5294a5294a52842108421084210842108421084210842108421084210739ce739ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842109083def7b9ce739cd6b5ad6b18c6318c62d6b5ad6b5ad6a5294a5294a5294a525294a5294a5294a5294a10842108421084210841ce739ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5210842108421084210842108421084210842108421084210842108421084 i,
    entry 3 0x5b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6c9249249249249249249249249249249249249249249249249249249249249249249249249249249249249249236db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6da492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492491249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249 i,
    entry 14 0x2261898401500540010006261898626189862610054015005401500540010004001000400189862618986261898626189862610054015005401500540150054015000400100040010004001000400189862618986261898626189862618986261005401500540150054015005401500540150004001000400100040010004001000400100040150054015000400100040150054015005401500040010004001000401500540150054015005401500540010004001000400100040010006261898626189862618986261898626189862618986261005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400189862618986261898626189862618986261898626189862618984015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001000400100062618986261000400100062618986261898626100040010004001000626189862618986261898626189840010004001000400100040010006261898626189862618986261898626189862618986261898400100040010004001000400100040010004001000400100040150054015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001000401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000401500540150054015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010006261898400100062618986261000400100062618986261898400100040010006261898626189862618984001000400100040010006261898626189862618986261898626189862618986261000400100040010004001000400100040010004001000626189862618986261898626189862618986261898626189840010004001000400100040010004001000400100040010004015005401500540150054015005401500540150054015005401500540150054001000400100040010004001000400100040010004001000400100040010004015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000401500540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100040010004015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100062618986261898626189862618986261898626189862618986261898626189862618986261898626189862618986261898401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150054001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010006261898400100062618986261000400100062618986261000400100062618986261898400100040010006261898626189862610004001000400100062618986261898626189862610004001000400100040010006261898626189862618986261898400100040010004001000400100062618986261898626189862618984001000400100040010004001000626189862618986261898626189862618986261000400100040010004001000400100040010006261898626189862618986261898626189862618986261898626189862618986261898626189862618986261898626189862610054015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100540150054015005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100040010004001898626189862618986261898626189862618986261898626189862610054015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001 i,
    entry 14 0x2af8abe226089800140052af8abe2af8abe2af889822608982260898001400500140050014abe2af8abe2af8abe2af8abe2af889822608982260898226089822600050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260005001400500140050014005001400500140052af8abe2af800500140052af8abe2af8abe2af8005001400500140052af8abe2af8abe2af8abe2af8abe00140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822608980014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2260898226089822608982260898226089822608982260898226000500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af889822608982af8abe2af8abe2af8898226089822608982af8abe2af8abe2af8abe2af8abe22608982260898226089822608982af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822608982af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af80050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe22608982af8abe2af889822608982af8abe2af8abe226089822608982af8abe2af8abe2af8abe2260898226089822608982af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822608982af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822608982af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af80050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe00140050014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe22608982af8abe2af889822608982af8abe2af889822608982af8abe2af8abe226089822608982af8abe2af8abe2af8898226089822608982af8abe2af8abe2af8abe2af88982260898226089822608982af8abe2af8abe2af8abe2af8abe22608982260898226089822608982af8abe2af8abe2af8abe2af8abe22608982260898226089822608982af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822608982260898226000500140050014005001400500140050014005001400500140050014 i,
    entry 8 0x201020102010504030201050403020105040302010807060504030201080706050403020108070605040302010a0908070605040302010a0908070605040302010c0a0908070605040302010302010302010504030201050403020108070605040302010907060504030201100e0c0a090807060504030201100e0c0a090807060504030201100e0c0a0908070605040302011512100e0c0a0908070605040302011512100e0c0a0908070605040302011512100e0c0a09080706050403020174016c01030201030201050403020105040302010807060504030201080706050403020112100e0c0a09080706050403020112100e0c0a0908070605040302011c181512100e0c0a0908070605040302011c181512100e0c0a090807060504030201201c181512100e0c0a090807060504030201201c181512100e0c0a09080706050403020125201c181512100e0c0a0908070605040302012b25201c181512100e0c0a09080706050403020163015a01b85201030103010503010503010804020108040201110b07040201110b07040201201c1815100e0c090705030201201c1815100e0c09070503020125201c1815100e0b08060403020125201c1815100e0b0806040302013a322b25201c181512100e0c0907050302013a322b25201c181512100e0c090705030201433a322b25201c181512100e0b080604030201433a322b25201c181512100e0b080604030201594d433a322b25201c181512100e0c0a09070504030201594d433a322b25201c181512100e0c0a0907050403020167594d433a322b25201c181512100e0c0a09080706050403020167594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a090807060504030201030106010601080601080601120501120501230d0401230d040127180b040127180b0401503d27180b0401503d27180b04015c482f1b0f0803015c482f1b0f080301603d27180d070301603d27180d0703017b603d2719110b070402017b603d2719110b070402019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a322b25201f1506019e897767594d433a322b25201f1506019e897767594d433a322b25201f150601 i,
    entry 11 0x7d0003f4000fd0003f4002003004007e800400600800fd000800c01001fa001c0300500800c01001fa001c0300500800c01001fa001c0300500800c01001fa00240400700c01402003004007e800901001c0300500800c01001fa002c0480800e0180280400600800fd0004007e8002003f4002003004007e800400600800fd000e0180280400600800fd00100180280400600800fd001e0340580901001c0300500800c01001fa003c0680b0120200380600a01001802003f400780d0160240400700c01402003004007e801402203c0680b0120200380600a01001802003f400a01101e0340580901001c0300500800c01001fa00500880f01a02c0480800e0180280400600800fd00e7f4035fd0004007e8002003f4002003004007e800400600800fd000e0180280400600800fd000e0180280400600800fd002203c0680b0120200380600a01001802003f400880f01a02c0480800e0180280400600800fd003605c0a01101e0340580901001c0300500800c01001fa006c0b81402203c0680b0120200380600a01001802003f400f81b02e0500880f01a02c0480800e0180280400600800fd003e06c0b81402203c0680b0120200380600a01001802003f401201f03605c0a01101e0340580901001c0300500800c01001fa00a81201f03605c0a01101e0340580901001c0300500800c01001fa018be8059fa02dc28fd0005f40017d000800be8004005f4003803003f4003803003f400800a00c00c00fd002002803003003f400f81b02e0500780d01602003004004007e801f03605c0a00f01a02c0400600800800fd004807c0d81702803c0680a00e01401802003f401201f03605c0a00f01a0280380500600800fd00720c41502403e06c0b81402203c0680b01001802002003f401c8310540900f81b02e0500880f01a02c0400600800800fd00840e41882a04807c0d8170280440780d01401c02803004007e80420720c41502403e06c0b81402203c0680a00e01401802003f402c04c0840e41882a04807c0d8170280440780d0160240400600800c01001fa0160260420720c41502403e06c0b81402203c0680b0120200300400600800fd00cc160260420720c41502403e06c0b81402203c0680b0120200380600a01001802003f40330580981081c8310540900f81b02e0500880f01a02c0480800e0180280400600800fd01101d8330580981081c8310540900f81b02e0500880f01a02c0480800e0180280400600800fd01101d8330580981081c8310540900f81b02e0500880f01a02c0480800e0180280400600800fd01101d8330580981081c8310540900f81b02e0500880f01a02c0480800e0180280400600800fd0005f4002fd000bf4003805fa001c02fd0022013e8011009f401100c007f401100c007f401301701400fe802602e02801fd009e0f01301701400fe804f0780980b80a007f402d84705c06807007005f402d84705c06807007005f402f83c04c05c06006005f402f83c04c05c06006005f403d05f0780980c01001401801801fa01e82f83c04c0600800a00c00c00fd013a2203b0660b0130210390620a81201f03605c0a01101e0340580901001c0300500800c01001fa0274440760cc160260420720c41502403e06c0b81402203c0680b0120200380600a01001802003f404e8880ec1982c04c0840e41882a04807c0d8170280440780d0160240400700c01402003004007e809d1101d8330580981081c83204c0600800b0120200380600a01001802003f404e8880ec1982c04c0840e4190260300400580901001c0300500800c01001fa0274440760cc160260420720c41502403e0780a005fa0274440760cc160260420720c41502403e0780a005fa0274440760cc160260420720c41502403e0780a005 i,
    entry 35 0x5ba46360097dc59c116e918d8025f7167045ba4636009973779996e918d8025fdbe6d349d84c25b8fb851ecb1778b9f0add231b004bfb7cda693b0984b71f70a3d962ef173e15ba4636009993edfe12b058adc64b2c6094475119a5db748c6c0135c05ed125cf79229c9d523e628fcb030cf18850f4b21224c5d9409b645e2b748c6c0135c05ed125cf79229c9d523e628fcb030cf18850f4b21224c5d9409b645e2b748c6c012da5480c24d4ae1a147e8c1e308cc8a9e6912b0f02ba1d2aea38c1f529cfab748c6c012821160aa439a45cfc6e66f6658aaf495170f3736a9e1222bf3cc0a3d88587a927697eef9172e42dd231b004a084582a90e69173f1b99bd9962abd2545c3cdcdaa78488afcf3028f62161ea49da5fbbe45cb90b748c6c0143d11b33e417eefbec6aa58aa88a5251a510ea29694a116d1157c0b25c41b7e20b192af05429255cdec24c35ba463600898e805690940a4d72dd231b00431a6c56581607654b6e918d8021b07452cc15fa799e7e22d4330f456ebb2edd231b0041c7512db7fae465c4f66081e79dd7f52325ba463600869c1ea9905f9d3dddfe3297d43e0546d81783442bace9acdea51c601a69edba4636009680540f7003e86841f2a7a8823c9c5c63a7585063a0e48623789bc26a9abdba4636009ba1a28eb2d3da0c864872e2ab4116cc6eb7efb647aef5c5aed59dfcd7acc3a4ee7fab6db2c84fad5d540869a09ac3f2b2b8cdb31b748c6c013743451d65a7b4190c90e5c556822d98dd6fdf6c8f5deb8b5dab3bf9af598749dcff56db65909f5abaa810d3413587e565719b6636e918d8026166168649b5cacc78f1472b0efe9500349f0ad2b0abc8890259761e4399ce61f850b1c054ffa9b69f8f6116a7883e54cf72d61badd231b004fbd6976f92a479a111bf2f5fe226a82e9242ec1fd76770713676e8f2ab2e9c4b34ab837500c0d56c214c8a6d27db118d8d78f5993086a59a45ec551ca56e918d8027deb4bb7c9523cd088df97aff11354174921760febb3b8389b3b747955974e259a55c1ba80606ab610a6453693ed88c6c6bc7acc984352cd22f62a8e52b748c6c01386f090ba3e8a8fad458b6d18986ddf9ec5064fbd1c9d2a928e3b9130b4a26ef70df08d9051262da84f84d733a3c4db261c72359abf02317157517dc06dba463600495e438656e918d8010fd3245cdba46360089751d615098fbce32dd231b0044ba8eb0a84c7de7196e918d80224277952c27b605ec80e580f6af99a5ddb6dd231b004484ef2a584f6c0bd901cb01ed5f334bbb6dba4636008ae0c43d10eaebea8e0f3e6b4fc0229e56c7cb87200cf258cc209d68f540ddba4636008ae0c43d10eaebea8e0f3e6b4fc0229e56c7cb87200cf258cc209d68f540ddba463600a6dd8ad9d418b53e5a7071ba97cbe34d6598806aefa109cccac7a01c520dd3eb3329917a5c7bb9eee9713eb9d1419dc0b8a7aa0736e467760b6e918d8029b762b675062d4f969c1c6ea5f2f8d35966201abbe8427332b1e807148374faccca645e971eee7bba5c4fae745067702e29ea81cdb919dd82dba46360098fe802971656da56e14d0324fbd0fd8f5b760f0c4e8e4a60ca49bbb34c6b31039989d5fb271524baf4765356c94885d2c6b97704567dbc37ea82e2bbad46d2220ea7b871997b748c6c012e5d762e2243cb24441a37cce1783adbc18e8a50cec5c28fb16c36a8195d7608e9fc26bc7e5efed704de4af2ce87c0985790f9774aa961a0f14bc6179fa853289e64e8bb49b16e918d8024a1fef1fc505a69e67f58324dcf408ed639c0abb29f366065c6e69905efbecd9c49ae56bfdd08dac8078da55768cf3bcaaa39d3a14cfa73352899844dd4f2f120809a61a355d2d467f7fdba463600912020c610ff5688f1f5ec0bb63c2051f256e719f360d66d71f8da04ed8d432b3852a959b654406af85b7cbd58d67ab02a164b7a5522943a52a057497ad38d6842ba6248fad64a787e49f6e918d80240ffae5c42c42242c7f406b6a8e88d39f65bf91add13398d0da7644286198c33ef48a17d95380eaa83d50d1535e4db42a357461153f90358ea716264194c7f197b095ae5abe124e73c6da3dc478e0b748c6c01348a88d5a37effd15c1aad18b67d780e9d6e5382474db93dbfd132e40b11a62e9a3964c0aa9f74d7897760aa9fbd3f4e5259a6412a1376461d3bb4ccd0a6a1fcd854ba1c779694144068d21fb16d323859da9ab748c6c007c967ffd6dd231b001c70e2c7cb748c6c00e9648e944cde12c81dba4636009a3aa1abb6e918d80268ea86aedba4636007c885085b249904b6add231b003e442842d924c825b56e918d8023082b97837edfca1d6ce4a213f6e918d8023082b97837edfca1d6ce4a213f6e918d80221a3120dbc287065272185710cd62bceaa158c8c73e5ba4636008868c4836f0a1c1949c8615c43358af3aa8563231cf96e918d802208b4afd40b4317d1776e7a9e8f868bfaa59505671930f2420a2674dc4240b682306716af224f5afa542cdc4fa958e149c8f41452dd231b004411695fa816862fa2eedcf53d1f0d17f54b2a0ace3261e484144ce9b884816d0460ce2d5e449eb5f4a859b89f52b1c29391e828a5ba4636008a9cf1bc1038f22625e2a69c7537d35b8f674e5ce9b4bf8206b898ea4a1d93147f2d9857b85c24eb2d85eb812813a9a0a5027534148de263376e918d8022a73c6f040e3c898978a9a71d4df4d6e3d9d3973a6d2fe081ae263a928764c51fcb6615ee17093acb617ae04a04ea6829409d4d05237898cddba4636008e150f9ab02489f711dd3822f2b739252bb65f99e4c4c321983c5663dd5b7ab0981f124f068870299441f72d29de5683279b764514678122dc8d3d3e6bd2b9745b3a23991b804374abc456e918d80234d0bdc840014f19e7649e80d6db63203c99475ff61305fb4f9258dddde48aace44ec939c06934260a219c449f5537da9d739b21d184a619ca3238dec54a996465688c0f7de50dd2af115ba4636008b5d85bd4fe713abd9d636c49a367344512657148dfabba01d0bd684b36462a077e06151d413d3494498da0920d7409126041ebf74c31817b888b4683951aba33c81f65058ba3eca0b1747c1662aa6dd231b0045460d6df7e31790d6e932711edaff0414ab24ac1aa95d0986806b2b2f8ce14d997e3d28bee0da349a35f9e88f82c43a52e49d5b025ef4fd22441e014dc8d06ff8a4faf035d81f5e06bb03e0b315536e918d80259ae728543d354c417ceb3cc9ee603a6dc1a8f2319a313ba9f495b9722e9eab7b5eb554bead681a6e7d1dd34c59c9f868efcf88751bb510d4a19090b4a427a5203876d5f7a810a2e9f07a21e04e223920f2be67241e57cce483caf99c50db730b748c6c012b223fc021aba31503ded38e6871fa2d424d2b8af0a586a17fbcadc128cb5550f58e40a4acc0c0934eed09ea5e79245b46ff09bb08cef641250b4ef79b2120145a53b3cd026884d89f10110cf489a1c8bcf7e739179efce722f3df9ce286db985ba46360092a21d80f0a0230fcde084da983796c283d6630b939cbd3cfa56d617a9f20a969d5aaa4df6bfc9497859a3551e439ad223290623f430753a1482ab5a3e9004efbd9200a6c33e399b86004727d380a4e3944fee9c420b2533830142f06fcf392a4deac02ca9bbbcef693753d66876e918d80245ad726e41f478fd4774bcd866dc941f9799585271eaf01ce83757aa8ce86a45c269f5357b19c3259a4e35c471e2c0c48be1109950a7b3125a0b51a7d93fe6439187ff9f5234e641fb141c9ff930a38ed2061e713d35d04e16458d59c0ee87fd37f108cb86f9d941a4def2f1125ba4636009a987323b1620ad7b1f6fc5740391eead5f684264ffac0bb2693163fb22dea95ee3d294d63c8d8e93957442113d33ac8a1c6cdedb40c2681ae81753e668f731770c9efbc79133d63a80327c5fae734e2057ca71c42c8ab73896e59c4716cfdaece39c1a8a1c8ddfe60396a51884738489d0ce8d01312dba4636009a987323b1620ad7b1f6fc5740391eead5f684264ffac0bb2693163fb22dea95ee3d294d63c8d8e93957442113d33ac8a1c6cdedb40c2681ae81753e668f731770c9efbc79133d63a80327c5fae734e2057ca71c42c8ab73896e59c4716cfdaece39c1a8a1c8ddfe60396a51884738489d0ce8d01312dba46360099f0a4771147eceaedf348e0b738a5fbd0767a4df524beddf24a561de21a729297d27b4ce291a9e927b3d13d11ede2dca18ff613a400a4f91e80f1e132cf60c31459f0e0fb1d3d592e7ca7c8182fb8e27bfa541c5b0090238d683710720f38cd0e52fdcec9ccada8dc39fa8ebce73ee143f0e92932a75ba4636007ef99573b6e918d80221146c6a5ba46360088451b1a96e918d801ea62c874c205f3c9fb748c6c00f531643a6102f9e4fdba46360072a4b2c5ad0676c74edd231b0039525962d6833b63a76e918d801d198b78d2f3013bdf4e0791f936e918d801d198b78d2f3013bdf4e0791f936e918d801c253d7fcaace4b10c4d90736349db9ae01edd231b00384a7aff9559c962189b20e6c693b735c03dba463600863393d22d04ddddb95303d88e29e7310c04e8ee696ca31f09d16dd231b004319c9e916826eeedca981ec4714f3988602747734b6518f84e8b6e918d8020c4b6dbfb32ce754d5bab7beda9738ebe1100985cc8a459af15d3dcb22abd6e918d8020c4b6dbfb32ce754d5bab7beda9738ebe1100985cc8a459af15d3dcb22abd6e918d801b5c29ff7ac509b5a44e510c4ec9464f5ff8fe6047bea17ce72083ea81f8b56e918d801b5c29ff7ac509b5a44e510c4ec9464f5ff8fe6047bea17ce72083ea81f8b56e918d801ddcdb9b3b152e4b025078222908f14a0d3cffe6a7551e813142b3964591e473bd102e0dfe16eb6997c16e6cb748c6c00eee6dcd9d8a972581283c11148478a5069e7ff353aa8f4098a159cb22c8f239de881706ff0b75b4cbe0b7365ba463600658b90c16b5cf299f94add15a425e3a44bf44e43669c7e75413d4eb8bf5eb9b86bbe0c33dc9dc3e624a2ecb0b9e31f481631f807b2c18827d055d6f3f6caff342df9579750742ba1b3ce6574e8fb94b2e9ea6114686f5a628f5e426a523603f20a4f2addd94ae3677a29343fb30521728c24a4cc63e39482dab9ab748c6c00cb172182d6b9e533f295ba2b484bc74897e89c86cd38fcea827a9d717ebd7370d77c1867b93b87cc4945d96173c63e902c63f00f6583104fa0abade7ed95fe685bf2af2ea0e85743679ccae9d1f72965d3d4c228d0deb4c51ebc84d4a46c07e4149e55bbb295c6cef452687f660a42e518494998c7c72905b57356e918d80194cbd560ad4c0d575526d2f0809705e849912bc9c201f80cc52f3aacb32ee6db74bf48ceb75e86987ccce482e51432905885add20b01b72f6156a1ddff2c061ccfc55d6f3f6caeb727b595ecbe2eb2d02114fa523c60488a53316f114be0c71229650b50252e35d708a43bd89e148832a152902136965209d183add231b002bfcb7b044f8c235c890e0c432109d8b1f39e3bf06fb37928331067b95f298c0a310f218ffe8c3e36315a0526ab45c0b0e9f1e428198d398da302e94fe463d370828cf0c64349ad2e3edf378bf3eb8730bcb824ee1fef649eda8d5ee3f6cc0bfd6e918d80161e8e58ea7a34529c4831c741e84738f9dcf10789389bb9061ce33acffc6a605882fb0c74e7bea9afdecbaa354e8c82075b55dcbccecfe92298637935a32be90c02697efa2f8db2236c71c6c4c66f3affe6f0e7a9b2dbe4fcca64ba1fc455640b748c6c0096fee5f590fc3f6b21f2fe5bb838f9fceb4681685158bec3475316624de352a2c078ee4f7c5dc80964e67db920f1a4ce2075916b62342ba280261e016081312d140b748c6c0096fee5f590fc3f6b21f2fe5bb838f9fceb4681685158bec3475316624de352a2c078ee4f7c5dc80964e67db920f1a4ce2075916b62342ba280261e016081312d140b748c6c009685faa050f1273c89f149562638c82708867bb56210be3a9afd964e8a6662a06d17fa4f39aaf0095d6160f12000c3bd205b10d3e2342ba280261e016081312d140 i⟩⟩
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
def select880 : ℕ → ℕ := entry 10 0x1395113951139511395154450d3c4e545511434f1395013e4f53c4e5425013e4f53c4ed2b4e5425013e4f53c4ed2b4e5414fd334c52f4b52b4e5374d5334c52f4b52b4a5274e5374d5334c52f4b52b4a5274e9384d9344c9304b92c4a92849939515444e545511395013e4f53c4e5404f93d4f1394dd354cd314bd2d4ad394dd354cd314bd2d4ad1a49523485124491f4791d47108419044692548d214491247d1e4751c421064111a4912248112449104390c429084190446d1a46116451124410e4310a42106411024011b4691845914449104390c42908419044090046d1945d1544d1143d0d42d0941d0540d013fcf1148e214939515444e545511395013e4f53c4e5404f93d4f1394dd354cd314bd2d4ad394dd354cd314bd2d4ad1a4691845914449124410e4310a421064111a4691845914449124410e4310a42106410fe3f4fb3e4ea3dcf53cce4390cf33ccf14852148523f8fc3e8f83a8f63d0f2390e433ccf33c5214852148f13c0ee3b0ea35ce8398e433ccf148521485214852148f13bced3ace935ce7394e333ccf148521485214852148e137cdd36cd935cd534cd133ccd32c52148521485214852388e0378dc368d8358d4348d0338cc328521485214852148522e052294522388a1493951139511394f93c4e53e4f1394c52d4ad394c52d4ad1a45110429064111a4511042906410f13c0ed3b0ea35ce8390cf33c52148523c4f03b4ec3a8d73a0e433ccf14852148e137cdd36cd935cd5344cf1485214852148e137cdd36cd935cd5344cf1485214852148c9320c6310c2300be2f05816058164541485214852148c931cc530cc12fcbd2ec5816058164541485214852148b82dcb52ccb12bcad2aca9160581605914c5214852148522e0b62d0b22c0ae2b0aa2a05816058164531485214852148a5290a22809e2709a260962509224058160581645914c521485214852294a32849f2749b26497254932448f16058160591645314852148521488e2348b22487214832047f1f47b1e4781605816059164591505314852148521488e2308a22086210822007e1f07a16877160581605816459150531485214852148761d4731c46f1b46b1a467194631845f1745b164591645915c561545414c5214852148761d4731c46f1b46b1a467194631845f1745b164591645915c561545414c5214852148761d0721c06e1b06a1a066190621805e1705a160581605815c561545414c521485214939511394f1394f1394d52b4e5354ad1a431044690c410f135c52148f135c52148e136cd114852384db34452148b82d8b02a859148522e0b62c0aa16452148a52849b24c5814c52148a52849b24c5814c521488c218801e85814c521488c218801e85814c52148751c06a1905e1605815052148521d4701a864178581605414852148511404e1304a12046110421003e0f03a0e0360d8360d8360d8350d0330c8310c02f0b82d144501384c1284811844108400f83c0e8380d8360d8360d8360d4340cc320c4300bc2e0b45113c4d12c4911c4510c410fc3d0ec390dc360d8360d8360d8350d0330c8310c02f0b82d685a06799c669986599465194651946519465194651946519465194651a167d9d66d9965d9565194651946519465194651946519465194651945ad936458f6358b62587615836057f5f57b68da25ad936458f6358b62587615836057f5f57b68da25ad926418e6318a62186611826017e5f17b68da2
theorem outside880 : Outside catalog880 1207 66 326 = true := by decide +kernel
theorem verified880 : book880.certified catalog880 1207 66 select880 = true := by decide +kernel
end Iris71.Geo.Radial
end
end
