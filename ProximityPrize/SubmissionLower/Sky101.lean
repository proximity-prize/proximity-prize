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
    (hc : Counts g Γ H) : Γ.card ≤ 3965 * seedDegree H + 23 := by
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
  have ha : planeA F ≤ 11800 := by exact_mod_cast b.seedA
  have hb := b.seedB
  have hi := q.axisI
  rw [Entry.I,Dual.B] at hi
  have hi' := mul_le_mul_of_nonneg_right he b.front
  have hg := q.axisG
  have hg' := mul_le_mul_of_nonneg_right he (degreeG_nn q.parent)
  obtain ⟨G,j⟩ := Slope.represent l.lift l.proportional p q.labels
  obtain ⟨_,_,_,_,_,u,_⟩ := q.packet.input q.tuning.low q.tuning.high
  have hn := q.number
  have ha' := j.first.trans_lt (ha.trans_lt (show 11800 < p7000 by decide))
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
       Γ.card ≤ 340000*(2130706433*planeB F+30100)) →
    (3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ 400000*(2130706433*planeB F+30100)) →
    ∃ i < D₁.size, Vote (D₁.item i) E (planeX F) (planeY F) (planeA F) (planeB F) N
def FirstVote := Voting Dual.Data.catalog880 E₁ 936 1485
def SecondVote := Voting Dual.Data.catalog1080 E₂ 1486 5331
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
       Γ.card ≤ 340000*(2130706433*planeB F+30100)) →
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
      (↑(n*numeratorSide x y 220000 k):ℚ)/↑(d*denominatorSide 220000) := by
  unfold floorH floorG Plane.fee Plane.a θ B numeratorSide numeratorF denominatorSide
  push_cast
  ring
theorem j_num (n d x y a : ℕ) :
    floorJ ((n:ℚ)/d) x y a =
      (↑(n*numeratorSide x y 3040000 a):ℚ)/↑(d*denominatorSide 3040000) := by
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
  entryOK r.H r.h u.rate (n*numeratorSide u.x u.y 220000 u.bl) (d*denominatorSide 220000) &&
  entryOK r.J r.j u.rate (n*numeratorSide u.x u.y 3040000 u.al) (d*denominatorSide 3040000) &&
  (decide (r.z = 0) ||
    (decide (numeratorF u.x u.y ≤ 6*88024) &&
      entryOK 0 r.z u.rate (220000*numeratorF u.x u.y) (88024*88024)))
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
def book880 : Book := ⟨2297, fun i => ⟨
    Iris71.Certificate.entry 5 0x8421084210842108421084210839ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294aa5294a5294a5294a5294a5294a5294a5294a5294a529294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a50842108421084210842108421084210842108421084210842108421084210739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318a52118c6318c6318c6318c6318c6318c6318c6318c6318c6318c62d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a94a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a529494a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a10842108421084210842108421084210842108421084210842108421084210842108421084210842108420e739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6314a420c63739ce739ce739ce739ce739ce739ce739ce739ce735ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b58c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a4a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5084210842108421084210842108421084210842108421084210842108421084210842108420e739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a521084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084842108421084210842108421084210841ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdee739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b18c6318c6318c6318c6318c6318c6318c5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6a5294a5294a5294a5294a5294a529494a5294a5294a5294a5294a5294a52842108421084210842108421084210739ce739ce739ce739ce739ce739ce739ce739ce7318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a521084210842108421084210842108421084210842108421084210842108421084210842108421084 i,
    Iris71.Certificate.entry 3 0x5b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6c92492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492491b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249 i,
    Iris71.Certificate.entry 14 0x226189862618986261898405101440510144051005401500540150054001000400100040018986261898626189862618986261898626189862618984051014405101440510144051014405101440510144015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000626189862618986261898626189862618986261898626189862610144051014405101440510144051014405101440510144051005401500540150054015005401500540150054015005401500540010004001000400100040010004001000400100040010004001898626189862618986261898626189862610144051014405101440510144051014405100540150054015005401500540150054015000400100040010004001000400100040010004051014405101440510144051014405101440510054015005401500540150054015005401500540150004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051005401500540150054015005401500540150054015005401500540010004001000400100040010004001000400100040010004001014405101440510144051014405101440510144051014405101440510054015005401500540150054015005401500540150054015005401500540010004001000400100040010004001000400100040010004001000626189862618986261898626189862618986261898626189862618986261898626189840510144051014405101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100062618986261898626189862618986261898626189862618986261898626189862618986261898405101440510144051014405101440510144051014405101440510144051014405101440510054015005401500540150054015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001000400100040010004001000400100040018986261898626189862618986261898626189862618984051014405101440510144051014405101440510144051000400100040010004001000400100040010004001000626189862618986261898626189862618986261898626189862618984051014405101440510144051014405101440510144051014405101440010004001000400100040010004001000400100040010004001000626189862618986261898626189862618986261898626189862618986261898405101440510144051014405101440510144051014405101440510144051014400100040010004001000400100040010004001000400100040010004001000626189862618986261898626189862618986261898626189862618986261898626189862618984051014405101440510144051014405101440510144051014405101440510144051014405101440010004001000400100040010004001000400100040010004001000400100040010004001000405101440510144051014405101440510144051014405101440510144051014405101440510144051005401500540150054015005401500540150054015005401500540150054015005401500540150054001000400100040010004001000400100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051014405101440510144051014405101440150054015005401500540150054015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001000400100040010004001000405101440510144051014405101440510144051014405101440510144051014405101440510144051005401500540150054015005401500540150054015005401500540150054015005401500540150054001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001898626189862618986261898626189862618984051014405101440510144051014405101440510004001000400100040010004001000400100062618986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405101440010004001000400100040010004001000400100040010004001898626189862618986261898626189862618986261898626101440510144051014405101440510144051014405101440510004001000400100040010004001000400100040010004001898626189862618986261898626189862618986261898626101440510144051014405101440510144051014405101440510004001000400100040010004001000400100040010004001898626189862618986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405101440510144051000400100040010004001000400100040010004001000400100040010004001898626189862618986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405101440510144051000400100040010004001000400100040010004001000400100040010004001014405101440510144051014405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540150054015005401500540150004001000400100040010004001000400100040010004001000400100040010004001014405101440510144051014405101440510144051014405101440510144051014405101440150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100040510144051014405101440510144051014405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100040010004001014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001898626189862618986261898626189862618986261898626189862618986261898626189862618986261898626189862610144051014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144001000400100040010004001000400100040010004001898626189862618986261898626189862618984051014405101440510144051014405101440510004001000400100040010004001000400100062618986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405101440010004001000400100040010004001000400100040010004001898626189862618986261898626189862618984051014405101440510144051014405101440510004001000400100040010004001000400100062618986261898626189862618986261014405101440510144051014405101440010004001000400100040010004001898626189862618986261898626189840510144051014405101440510144051000400100040010004001000400100062618986261898626189862618984051014405101440510144051014400100040010004001000400100062618986261898626189862618984051014405101440510144051014400100040010004001000400100062618986261898626189862618984051014405101440510144051014400100040010004001000400100062618986261898626189862618986261898626101440510144051014405101440510144051014400100040010004001000400100040010004001898626189862618986261898626189862618986261898626189862618986261898626189862618986261898626189862618984051014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510054015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400101440510144051014405101440510144051014405101440510144051014405101440510144051014403d00f403d00f403d00f403d00f403d00f403d00f403d00f403d00f403d00f403d00f403d00f403d00c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c002500940250094025009402500940250094025009402500940250094025009402500940250094025007001c007001c007001c007001c007001c007001c007001c007001c007001c007001c007001c00700150054015005401500540150054015005401500540150054015005401500540150054015005401500400100040010004001000400100040010004001000400100040010004001000400100040010004000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c002000800200080020008002000800200080020008002000800200080020008002000800200080020004001000400100040010004001000400100040010004001000400100040010004001000400100040008002000800200080020008002000800200080020008002000800200080020008002000800200080010004001000400100040010004001000400100040010004001000400100040010004001000400189862618986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405101440510054015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001 i,
    Iris71.Certificate.entry 14 0x2af8abe2af8abe2af8abe22608982260898226001400500140050014001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089800500140050014005001400500140050014005001400500050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822608982260014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226001400500140050014005001400500140050005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8014005001400500140050014005001400500140050005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050014001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2260898226089822608982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822600140050014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2260898226089822608982260898226089822608982260898226089822608980050014005001400500140050014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050014005001400500140050014001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe005001400500140050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8014005001400500140050014005001400500140050014005001400500140050014005001400500140014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982260898226089800500140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982260898226089822608982260014005001400500140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982260898226089822608982260014005001400500140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050014005001400500050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050014005001400500140050014001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982260898226089800500140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089800500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2260898226089822608982260898226001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe226089822608982260898226089800500140050014005001400500142af8abe2af8abe2af8abe2af8abe226089822608982260898226089800500140050014005001400500142af8abe2af8abe2af8abe2af8abe226089822608982260898226089800500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe00500140050014005001400500140050014005001400500140050014005001400500140050014005000f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f002f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00900240090024009002400900240090024009002400900240090024009002400900240090024009001b006c01b006c01b006c01b006c01b006c01b006c01b006c01b006c01b006c01b006c01b006c01b00500140050014005001400500140050014005001400500140050014005001400500140050014005000f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c007001c007001c007001c007001c007001c007001c007001c007001c007001c007001c007001c007000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c00100040010004001000400100040010004001000400100040010004001000400100040010004001abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014 i,
    Iris71.Certificate.entry 8 0x6050403020105040302010504030201050403020113100d0b090807060504030201100d0b09080706050403020113100d0b09080706050403020113100d0b0908070605040302011c1713100d0b0908070605040302011713100d0b0908070605040302011c1713100d0b0908070605040302011c1713100d0b0908070605040302010a0908070605040302010a0908070605040302010a0908070605040302010c0a0908070605040302010d0b090807060504030201100d0b090807060504030201100d0b0908070605040302011713100d0b0908070605040302011c1713100d0b0908070605040302011c1713100d0b090807060504030201221c1713100d0b0908070605040302012a221c1713100d0b0908070605040302012a221c1713100d0b090706050403020140342a221c1713100e0c0a09080706050403020140342a221c1713100e0c0a09080706050403020140342a221c1713100e0c0a09080706050403020140342a221c1713100e0c0a0908070605040302015b493b3027201a1512100e0c0a090807060504030201493b3027201a1512100e0c0a0908070605040302015b493b3027201a1512100e0c0a0908070605040302015b493b3027201a1512100e0c0a09080706050403020174016c0113100d0b09080706050403020113100d0b09080706050403020113100d0b090807060504030201221c1713100d0b090807060504030201221c1713100d0b090807060504030201221c1713100d0b090807060504030201342a221c1713100d0b090807060504030201342a221c1713100d0b090807060504030201342a221c1713100d0b090807060504030201614e3f3329211b1612100e0c0a090807060504030201614e3f3329211b1612100e0c0a090807060504030201614e3f3329211b1612100e0c0a090807060504030201624f40342a221c181512100e0c0a090807060504030201624f40342a221c181512100e0c0a090807060504030201624f40342a221c181512100e0c0a0908070605040302015b493b3027201c181512100e0c0a0908070605040302015b493b3027201c181512100e0c0a0908070605040302015b493b3027201c181512100e0c0a0908070605040302015847392e25201c181512100e0c0a0908070605040302015847392e25201c181512100e0c0a090807060504030201665242352b25201c181512100e0c0a09080706050403020163015a01b85201100d0b0908070605040301100d0b0908070605040301100d0b09080706050403012a221c1713100d0b090807060503012a221c1713100d0b090807060503012a221c1713100d0b09080706050301342a221c1713100d0b0908040201342a221c1713100d0b0908040201342a221c1713100d0b09080402015b493b3027201a15110b070402015b493b3027201a15110b070402015b493b3027201a15110b070402015b493b3027201c1815100e0c0907050302015b493b3027201c1815100e0c0907050302015b493b3027201c1815100e0c0907050302015847392e25201c1815100e0b0806040302015847392e25201c1815100e0b0806040302015847392e25201c1815100e0b08060403020159483a322b25201c181512100e0c09070503020159483a322b25201c181512100e0c09070503020159483a322b25201c181512100e0c0907050302016753433a322b25201c181512100e0b0806040302016753433a322b25201c181512100e0b0806040302016753433a322b25201c181512100e0b080604030201594d433a322b25201c181512100e0c0a09070504030201594d433a322b25201c181512100e0c0a09070504030201594d433a322b25201c181512100e0c0a0907050403020167594d433a322b25201c181512100e0c0a09080706050403020167594d433a322b25201c181512100e0c0a09080706050403020167594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a090807060504030201897767594d433a322b25201c181512100e0c0a0908070605040302011713100d0b09080706050403011713100d0b09080706050403011c1713100d0b09080706011c1713100d0b09080706011c1713100d0b09080706014f40342a221c1713100d0b090806014f40342a221c1713100d0b090806014f40342a221c1713100d0b09080601614e3f3329211b16120501614e3f3329211b16120501614e3f3329211b16120501665242352b230d0401665242352b230d0401665242352b230d04015b493b3027180b04015b493b3027180b04015b493b3027180b040163503d27180b040163503d27180b040163503d27180b04015c482f1b0f0803015c482f1b0f0803015c482f1b0f080301603d27180d070301603d27180d070301603d27180d0703017b603d2719110b070402017b603d2719110b070402017b603d2719110b070402019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a322b25201c181512100e0c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a332719110c0a0908070605040302019e897767594d433a322b25201f1506019e897767594d433a322b25201f1506019e897767594d433a322b25201f1506019e897767594d433a322b25201f150601 i,
    Iris71.Certificate.entry 11 0x7d000a01001802003f4002003004007e800400600800fd000800c01001fa00480780c0140200380600a01001802003f400780c0140200380600a01001802003f400900f0180280400700c01402003004007e801201e0300500800e0180280400600800fd00360580900f0180280400700c01402003004007e801602403c0600a01001c0300500800c01001fa006c0b01201e0300500800e0180280400600800fd00360580900f0180280400700c01402003004007e800901001c0300500800c01001fa00240400700c01402003004007e800901001c0300500800c01001fa002c0480800e0180280400600800fd00180280400700c01402003004007e800f0180280400700c01402003004007e800f0180280400700c01402003004007e801602403c0600a01001c0300500800c01001fa006c0b01201e0300500800e0180280400600800fd00360580900f0180280400700c01402003004007e80210360580900f0180280400700c01402003004007e802904206c0b01201e0300500800e0180280400600800fd00520840d81602403c0600a0100180280400600800fd007e0cc148210360580900f01a02c0480800e0180280400600800fd007e0cc148210360580900f01a02c0480800e0180280400600800fd007e0cc148210360580900f01a02c0480800e0180280400600800fd007e0cc148210360580900f01a02c0480800e0180280400600800fd00b41201d02f04c07c0c81402203c0680b0120200380600a01001802003f402403a05e0980f8190280440780d0160240400700c01402003004007e805a0900e81782603e0640a01101e0340580901001c0300500800c01001fa01682403a05e0980f8190280440780d0160240400700c01402003004007e8073fa01afe801201e0300500800e0180280400600800fd002403c0600a01001c0300500800c01001fa00480780c0140200380600a01001802003f401081b02c0480780c0140200380600a01001802003f401081b02c0480780c0140200380600a01001802003f401081b02c0480780c0140200380600a01001802003f401982904206c0b01201e0300500800e0180280400600800fd00660a41081b02c0480780c0140200380600a01001802003f401982904206c0b01201e0300500800e0180280400600800fd00c01341f0320500800d01502203c0680b0120200380600a01001802003f403004d07c0c8140200340540880f01a02c0480800e0180280400600800fd00c01341f0320500800d01502203c0680b0120200380600a01001802003f403084e07e0cc1482103605c0a01101e0340580901001c0300500800c01001fa01842703f0660a41081b02e0500880f01a02c0480800e0180280400600800fd00c21381f8330520840d8170280440780d0160240400700c01402003004007e805a0900e81782603e06c0b81402203c0680b0120200380600a01001802003f402d0480740bc1301f03605c0a01101e0340580901001c0300500800c01001fa01682403a05e0980f81b02e0500880f01a02c0480800e0180280400600800fd00ae1181c02d04807c0d8170280440780d0160240400700c01402003004007e805708c0e01682403e06c0b81402203c0680b0120200380600a01001802003f40328510820d01502403e06c0b81402203c0680b0120200380600a01001802003f40317d00b3f405b851fa003c0600a01001c0300500800c017d001e0300500800e0180280400600be800f0180280400700c01402003005f40148210360580900f0180280400700c01402002fa00a41081b02c0480780c0140200380600a010017d00520840d81602403c0600a01001c0300500800be80330520840d81602403c0600a01001c01801fa00cc148210360580900f01802804007006007e80330520840d81602403c0600a01001c01801fa01682403a05e0980f81902804005006006007e805a0900e81782603e0640a01001401801801fa01682403a05e0980f81902804005006006007e805a0900e81782603e06c0b81401e0340580800c01001001fa01682403a05e0980f81b02e0500780d01602003004004007e805a0900e81782603e06c0b81401e0340580800c01001001fa015c2303805a0900f81b02e0500780d01401c02803004007e805708c0e01682403e06c0b81401e0340500700a00c01001fa015c2303805a0900f81b02e0500780d01401c02803004007e805808e0e41882a04807c0d8170280440780d01602003004004007e805808e0e41882a04807c0d8170280440780d01602003004004007e805808e0e41882a04807c0d8170280440780d01602003004004007e80660a41081c8310540900f81b02e0500880f01a0280380500600800fd00cc148210390620a81201f03605c0a01101e0340500700a00c01001fa0198290420720c41502403e06c0b81402203c0680a00e01401802003f402c04c0840e41882a04807c0d8170280440780d0160240400600800c01001fa0160260420720c41502403e06c0b81402203c0680b0120200300400600800fd00b0130210390620a81201f03605c0a01101e0340580901001802003004007e80660b0130210390620a81201f03605c0a01101e0340580901001c0300500800c01001fa01982c04c0840e41882a04807c0d8170280440780d0160240400700c01402003004007e80660b0130210390620a81201f03605c0a01101e0340580901001c0300500800c01001fa02203b0660b0130210390620a81201f03605c0a01101e0340580901001c0300500800c01001fa02203b0660b0130210390620a81201f03605c0a01101e0340580901001c0300500800c01001fa02203b0660b0130210390620a81201f03605c0a01101e0340580901001c0300500800c01001fa02203b0660b0130210390620a81201f03605c0a01101e0340580901001c0300500800c01001fa00580900f0180280400700c01402003005f400b01201e0300500800e0180280400600be801b02c0480780c0140200380600bf400d81602403c0600a01001c03005fa006c0b01201e0300500800e01802fd009c0fc1982904206c0b01201e0300500800e017e804e07e0cc148210360580900f0180280400700bf402703f0660a41081b02c0480780c01402003805fa01802683e0640a01001a02a044027d00c01341f0320500800d015022013e806009a0f8190280400680a811009f40328510820d01502201800fe80650a21041a02a04403001fd00ca1442083405408806003fa01682403a05e0980b80a007f402d0480740bc1301701400fe805a0900e81782602e02801fd00c413c1e02602e02801fd00c413c1e02602e02801fd00c413c1e02602e02801fd00b611c1701a01c01c017d00b611c1701a01c01c017d00b611c1701a01c01c017d00be0f013017018018017d00be0f013017018018017d00be0f013017018018017d00f417c1e02603004005006006007e807a0be0f01301802002803003003f403d05f0780980c01001401801801fa0274440760cc160260420720c41502403e06c0b81402203c0680b0120200380600a01001802003f404e8880ec1982c04c0840e41882a04807c0d8170280440780d0160240400700c01402003004007e809d1101d8330580981081c8310540900f81b02e0500880f01a02c0480800e0180280400600800fd013a2203b0660b0130210390620a81201f03605c0a01101e0340580901001c0300500800c01001fa0274440760cc160260420720c81301802002c0480800e0180280400600800fd013a2203b0660b0130210390640980c0100160240400700c01402003004007e809d1101d8330580981081c83204c0600800b0120200380600a01001802003f404e8880ec1982c04c0840e4190260300400580901001c0300500800c01001fa0274440760cc160260420720c81301802002c0480800e0180280400600800fd013a2203b0660b0130210390640980c0100160240400700c01402003004007e809d1101d8330580981081c83204c0600800b0120200380600a01001802003f404e8880ec1982c04c0840e4190260300400580901001c0300500800c01001fa0274440760cc160260420720c81301802002c0480800e0180280400600800fd013a2203b0660b0130210390640980c0100160240400700c01402003004007e809d1101d8330580981081c83204c0600800b0120200380600a01001802003f404e8880ec1982c04c0840e4190260300400580901001c0300500800c01001fa0274440760cc160260420720c41502403e0780a005fa0274440760cc160260420720c41502403e0780a005fa0274440760cc160260420720c41502403e0780a005fa0274440760cc160260420720c41502403e0780a005 i,
    Iris71.Certificate.entry 35 0x5ba463600b6e2d41e136c99dcee04b75834b3ac76ae1535f1dd1b6e918d802c167928849cfd525277a78ace0ca2ff9232dd231b0051d9c0280891ec476eddee626c1724c17e2dba463600a26c347e710663e645b9869fd82e1ea5645b748c6c0154da6349a5eee9f4a414a2333676dc114aacc2ead2dd8001f279adaf4ac64560b856b2a65efa3c54b799c42a95cd46745258a75316e918d802b3f83dc84ac46dce788e8071caec051f8a9beab5197b56fa783665c87c066c80418a3190d486ccb22a5bfb36474c07b16e918d802cc6e1120501e4354d8a9160720fd1074be1b4b1b63cb3837c79c626d69d14baf7ca1d56dee5d632de13d7105c39a1baab9266195add231b00595a5af609fc4ddbf91453cbf49f86e597e36675881966ae835fec45ea1a6574a1d010ad94f7c9b5b8028f48b8b98843d7229a71e5ba463600a3456fda91d648a4cdf6ce5bc0b9c8c3e10655a878fcbf9bf81254e8ae58828ef03eda518cb0114a28cc015942abe9262829d5b7451d746dcca30431ad2dd231b0051981851c9067e60db0b3d766c5d86a9d5bb84c47373633149cd8c42a6430188ce1c6b3113968156209bf77ec40e25bf5915198d7b24d9216bb748c6c01592e822c25e49f97c42f9faa287bf9b517cda6f512b5a07ea766adb2c6ebd5a4ae457cb4a4a6ad5698b1a7dad31b377a5a946fde8b94239ecd74650e4bdba463600acfe0f7212fb4f8ab61909b9edbe212af9d6dac3375ad11d8a8b96f7938112d6b982df5af5117e8b637ca8a56d96653aadd50c6ca5c86b0e40ba28af59edd231b0028d2485325119d46e2a1a6fdfdd415c371a2810b9dc54fdd6d3829f3f45db944d0ed78a8909be1fb748c6c00c3a7102cd87c0dfe030ed9d84561db1e6f0c3df38efd888332dd310ad9c0d64857a4b8ca071fc96dd231b002d26fd8b05a54c0f90b4cb9c1196adacc6cad79e0f455b50dd7c0b6da8bd15766260cf2f06f8863b748c6c00c799c6bb56b5c4243ad77542f05aeebe608b66876e616d9f22f72df78e9ab5bebfffb2bc4c2e0f976340fc05ba4636009d837f86b19cc38ad1d7ad672436f3ec3dc649d2bc02b7a625c8d4b29012ba5ef712a94aadf3e8894d54bb2add231b0055f537fd49060443df029971d71b112fa8fb247535745c61a8106a7de5f4792f868f67a2bc5a315440c9d222881315132dd231b00562bd6aa890e2f17d70366f5b49b26b2730b27a419dd5caae521ea8891676d3074c53d22e05517c4467af4208909318f6dd231b004fcc7dd868a393eabefaa679d5dad0ed66ab17d30aa7547f50552a13821b3d32e135bfa4ebe7afb49600fc8c932b4e4b924484f0924681651ab748c6c0152aca7cde4cb5499dbf8d35d8072f46cbb2c54e0fcf56accb1e5a6d08648849db29c468c71b8a2d0d93b609218df4e1c434855f788601c6d110bb2c9e95ba463600a9f9fdd7f27a793765fec454d8b9be57e7c631bf809cb6669561537f67663a5199d872468c984b6876a948190df48eb121cf5359243491a0e4865e251b6dd231b004fa225d288af3b6176f474eddedb03877ba31e5e42735828b6606a83fb4afd27a8e26ba4a5c481f4910a8c9091a95306d238be70824504cc94488b639589176b2d32dd231b00543bf8a5590e62e3e8fc976fdfdbdf86bddb11a0bcd15b3682592a091873f13434656021e13b84c42d200e26858773cbd0b99418da175ca71b42db880888633201ed0d0b52195ba463600accaa8441268e6ffe2039eaa4a38b06c3d563dd4b16eb8cf983f144c38a5826b3c152b4c83cd58e86666d3590d063a4521b6332e9434db18488708e9e690f54f4e9dba463600a186dec9f15eaaeabde2b645fdb453f22ec5d854883aa90e57575332b782aa33c256ad463fd4b368d15ffba900c368639ff13c0da3ed4e7d847d095cc64f89462e99f3b2b0d03e78a82327cd5e6e00f93a216b5ba463600abce50a81284b89cda044e760d381288b436496188b0b684540814d2e8089a65300ab74cc9488c49ae1012fd1ab1dde1a334acb0a455b5ec0a8a91275ad13a2788922c90ce1b4594cdacc8b6003795183a7144dba463600a40ba10e11abb18ba1ec07c5bcb57ce73d05fdb02450adeec63393d3a6d0ca48eccd0a492fba4ce9383ce8290dad4e98219ff520f42818666a849e1174508d0097ca16b6b70042eb465b28685883b10ed07681dba463600a36d0c61f1a79a046de9c86a12b57b02352600560fa6ae13f5a6d3e0f7385a49e040c3496689ff6943b1277d0f55625e21ce171b04321b03e2861c866790c2f7c2ca17d8b0224348f3054870c29f550f625d02dba463600b2e81d1a12ebbde68e0a6d52d7b904911f7646c7bebab56e0afd54ba0d74924db143a34567e828a8a741ccf51419724822c5da1163ed5ae5047d47865a4f8c243cf1f0933d183ded147647b5903f04f8c72d611f186e9fa3e4d643516e918d80284f4419dc5b43f0407a16b64f2d7ce8a2b186f7d20aacf5cef2650400ecc697a0d9ec92f07cb21a5eef214e4ca722a0a8b187fc9d15ac866aa291bfafb450d671c08a3bc5ca91414792d22e4a34eb4617456ac8ca8a67fedd231b005abfd713099ce3f4030a386f7c1d1b0594b3372987425d349c72aab5662935313e8a80a430fd4004843d97c290e0ba8992547d266a164a90a642b4632b08500dc8e90aa6c144a16299df342bf2722286f1213450ffa7385a238c3312b748c6c016b662aa8267b42df5429247f7b74905f574ce0a854b1759b99ffaaf6bc7314cafd60589103a371d21f92a6b247ebaab449d07fd0686006bad50c4b989a216f0ba6443013ef4e8630301710c32312e21ec8da8f4457c604489cd4e27edd231b0024af21c32b748c6c0087e9922e6dd231b00564466f6596eac2ddefdb204111bd506102aec6d468a55ae37d829bc6957e9170498089f2ea1ded3769764487c26cef6cefdae979dba463600b2e81d1a138f8a2f2a0eaa7b36b9d3dd02d6130714bcb22b89cf94434b7f3a45b3c6a341131beba74181aabcf84d9ded9dfb5d2f3b748c6c0160b3c944268ea8ab8c0f90593f720c1b39ebf7ebdc455fae387b27f63debc47c34cb0a80cb7c490e5fda7149f09b3bdb3bf6ba5e76e918d8029734dc02c709f4ef67aac71b84d2a92757578a323f9280cfe0de4894520547b4394ac4e733da391b1b00fc4336f7d6cc7bc5f1904f02f9a6c9d1ad61b0385c404d96e918d802af98e5adc9b89265c7f8202b08daf65bfd58831dc9229b4818384bb585f5880b04400cf1cab7831c665762735fefe2ea7bc5f1904f02f9a6c9d1ad61b0385c404d96e918d802a6f901cb48bc3c6d87dc6bc4c4d7fd25af582de6a4aa935781204abe3c1d27f46c67cceeeefa5b1c1dcf041358e1c9a07bc5f1904f02f9a6c9d1ad61b0385c404d96e918d8028ca8e60e44ebf5bdc752e62df8cc13cb22562e4aaa42712f5e2046eece9e47c86876f0e7bc57d91949a13843eb7a11ec7a3d81b94ee1a729c9cf6a5eb23852e2cae6d719fc48d4813d33dba463600a95c184991e36c22a9e7305db8351e9b03f5c6028e4aa30751e8928807b31a097e70b93cd30ca426a62046c8fade847b1e8f606e53b869ca7273da97ac8e14b8b2b9b5c67f1235204f4cf6e918d8029bfb547746995e2bb7828f541ad1d2c5b716ce2b7ff28526303d49556ff4480fb207a8f0ea302d1a625fb8b3eb7a11ec7a3d81b94ee1a729c9cf6a5eb23852e2cae6d719fc48d4813d33dba463600a67a6d0b517bb09d09dedf56a833606729358e57bb5e9a3bd05c9150005a91f39f4b1c4b4a27b62911ce84b519dfc76022417bf943d6dec82a780907328e804bf7b1c50b88a2374222fc26bbf4fc10d21c18a61995dad0431cce0eb36e918d802b156de3cc87038fb37c205c3aad56fdd9b971fcfe59a831bbaf14852e947e82eea9abd2d289ed8a4473a12d4677f1d808905efe50f5b7b20a9e0241cca3a012fdec7142e2288dd088bf09aefd3f0434870629866576b410c73383acdba463600a9c3c826d1d85a9159e95bf026b49759bbe5b2a6b4aa9ebd249251da0c2372058db7854b4a27b62911ce84b519dfc76022417bf943d6dec82a780907328e804bf7b1c50b88a2374222fc26bbf4fc10d21c18a61995dad0431cce0eb36e918d80241ae7413bd96bb8a26a595fb4cb9dd26389479a80dc244bb1fb4450fc22587db2b10a4f09e54291c2e18fda380de739c6f9a78314e0b09ba3996266e3e3284ba56664dcb8280c8eb8f0a19122053831f510f6e63f317fdcc7a7a40298fdfc1c3b748c6c0113f401fc9d6d38dfd32d01262f58cde72929ca9ef8fd1577c4d1a287e112c3ed958852784f2a148dc9abd179ada3b76f35b5a5f066c48faee4c3f048e8187706e0b30b86fbb4616f1e8e0c2aadce2986865ce630db3c93461ee8e880c4c26727dba4636008b4ae50caedf620b9599ceaafbacce8382c4ee5fe0668bdc4083110f9a6989ef2af14a3b48e8f106c9777054d785a6cc9aed3a3a936435b20c626e2a554c47c5b3d98889e7b230e7abf0a61fc982d0c3ef7a9a18937e2db3123cd18262932b9eadd231b003b9eba52f66547c7deb222dd0c93cc4ec06237af79764228a91a47cae7511cebf1a4e19d45a0ac5374f5448e6e2528454dccc2ca89bd1b092e3275543d064c51d208c8cc01bd19111f77c3229c66ca6447fc8ccc8dfa6c7192ef79aa32842f80d6e918d801c7afedb830eccb306552b2ba6897514effd0f6b2442a114548d23e573a88e73047f5a8e13e830b9aa0ec4db35446be486aea48714d8626de6189fbff0631338462c62174170cc49386051898387063156339e0631f5372cc76625ce1912da510b748c6c00e3f1e862588a0b4ae2a9926c5f4c067784287de84cfd0618be429eb441cb838aac080c70fd3f78cd620e5ee9ab23be2a358edaa3e6c6636d24c5c2f9d398b22c92d3139c0bee62a6f2748c57b8dcd98d21eba631dbc9dd4644ce3e64c9c186795ba4636006d029fc52bd022d66d4a007306a4bc966ee4124a6176789b3b054ebc597189cc2c59323935e44de6c40187a4d90ae40a1b3a1f83e3719bee0e64375e8c8c8625c5b1914bc3b132446e6a264b3d7e9cca320c769958415fe32ef95b20666734c7add231b0034e6bcd7f5bd000a92a04d1b3091d85c06d2092530bb3c4d9d82a72ef05ad4dd9f2a2e9bad327d3346c2829a6983731dcd49f70309b0073475311d00c42628655954c5efbfa898deb950431f7dc8766455317f0ca476c999977cad9033703163d6e918d801cba042beb16d7484955f22eb7696e1bb585168d0b19200f60b4a3b4f880327152d5e74de3487b11bbfa165b348cc1e8069bcd5048d50317839b1d5652a3156d8f0062f7ed210c71a2b5498f5e4fe3322928f5a64f41a558cb0bcb6a19a261c2f33c6dabff6e918d800f92cfffadba46360038e1c58f96e918d801d2c91d2899bc25903b748c6c015d259780e4710bd4ebef55a59068a0226d0be7c4a2ed540be29b257fbacfd416a261026f4cc43f51679d6e85ba463600b21f2cac129636c6e2025ed095b56ca728f614445f70ada2e202932a89d53216f28eed38f1e18c88b3ceb742dd231b0058ab1e1f0940ec1937001c5c001a99c24bf3079bebd85689560e298d4f65950ad6b72a9c6e3f3e9459e75ba16e918d802c48b54404a6b655017e717196ad871e0f4d71bfb760a8bd6aa6044f2ccdd07a67bf8a4cf28c98d97e21d7f52c5bbb52652da99ef0e0f499a5a106e7697b748c6c01696422dc2600b43f1408e35a0d6e817f18ebcf3e51194d1be35ea33c15e243e9b28e2a6a0b6c398c39cefc996ba075932a87d83fa707a4cd2d08373b4bdba463600b3e9210012ed9ebdda02e2050fb708abc755e2e37664a5e47fd01194363c11f354c52a34dc950226197aaee4b592aefd153cb94a0383d26696841b9da5edd231b0053b12cdc28cfe379f2ebe7bba75957d7ff62b75bb3224ad5e39ca85aebd198e2a714d399c3735dc2cc81e5327e9034a14ca1005da98968b33bb748c6c0155b51b282407285acbc464cb05679aab52ab1d0ef521323083442236e846b3a0eecbb069aefb4e8b7b295881fa40d28532840176a625a2cceedd231b0055349e6f78f9a564baf078cc9a19d56f8d0ac56a8bcd4c5933d12889e98338e7d421239a65ddf9e2deca56207e9034a14ca1005da98968b33bb748c6c012ecc12311f9b72aacb55836b865b86893ac9c481ad951280c6a91dd0be52b34b955fd47b346ff44d956b4c799c33e41f305c1e6f24dda2fdb2dd231b004d436cad28114e0a70da0f9a2757622e27f27f629e92464065e087a349d030d8511f719ecd1bfd13655ad31e670cf907cc6687b0c93768bf6cb748c6c01339a0f8560246db1636582d1205d3db38629f5872d3d1865d1061e7c379c236028a09c7b346ff44d956b4c799c33e41f31f4960744dda2fdb2dd231b00322fe030255636c3ae92cddb96d0238540c9c666281b3d7aa1bba74e18f0d8d7bdbd241c0b9f0f42dba14fbc586aa8720ba9ba1cb949aef65b28fa01c42566412d488fe68ad811acf2a89b748c6c00cce3c6e795ce5a0bca57d7842a42109a162745ba5300f5ea86ee9d3863c3635ef6f490702e7c3d0b6e853ef161aaa1c82ea6e872e526bbd96ca51aa4ef1675c9efa23f9a2b6046b3caa26dd231b0032eaa32b556c6f9f2c9551c6fa507213a789cf7142353d7aa1bba74e18f0d8d7bdbd241c0b9f0f42dba14fbc586aa8720ba9ba1cb949aef65b299350b365acffab848fe68ad811acf2a89b748c6c00a793a1ad121ce1a181f73e37df37ec55ca67d32006d4ea6f0d3c9b3ee2339326bf448c6994fd2a8acf84e919680deffa2c82b98ca4f3a95944a5aea3ee90b6aa478216d548f041d06d75add231b002ac2700544a02ed08e80a546e8ce52383fb1f4c801b53a9bc34f26cfb88ce4c9afd1231a653f4aa2b3e13a465a037bfe8b20ae6329475f22a22b3336ee244cee978088a3b2c310ef396a5b748c6c00aa1e800a9267483cb200434f713906c69827d32006d4ea6f0d3c9b3ee2339326bf448c6994fd2a8acf84e919680deffa2cd5fd74e52b3db2c8af325e6c91724269422c63358c4531fae7edd231b0026bcff0114399883848054260e0e94825829af0642ca31e0ab6725c1a9830cb2319f66157c4c1eb2a94b8d5450cfbe358a0492324140632a772c0f23346521fe614cab27591b179f6c168235732454468b937aedd231b0025dd0c7ec4212bc5208054260e0e94825829af0642ca31e0ab6725c1a9830cb03e1632152f7d8802a034a78a50097bd909f462dc993e6be3232c0f23346521fe614cac1d37a317dfa78de23cad95d847aa3c6cadd231b002600ecd7c4242aa8247f890a7e8e73cd8249ab5a78bd3189a242e5b53c8760af6c4659153e5b0be2a1cb630a5035e9be49f9d32ea93f343c502c2c4c82052596fedcaca88e5817f70988323fadc0ae47e4f3136dd231b0027a4bfc6944adb8f447ddff0310e5cff2159a8b27d8d312df221e5b9f75394ad2da406156228eac28e2d586e520ebb6809e0b6c6613c743a242b29d96345ad2901a4aaa983c016fff77d3251a26f684a6af4c60958cd902dba4636004d9ee66a4865ac1ef0fbbfe0621cb9fe42b35164fb1a625be443cb73eea7295433d4002a29d360050a99e19ca1ec0e3e93a21c11d278e8744856d4298e4b7a8123715acae2b62ef0974dc4bdfdfbb49907a88c1342efeabb748c6c009bafdfcf90db66eb19f48b2b6038fd26cb8694fd0fc4c3103c9d16b63d7332aa130acc548ae4748a1b21a8d144a93d10275c0f23e4f5530ac4ae1e3da4970c97d212b8a5f7365e5c841ec98785a0f13298b06026a0e03316e918d8010fa8bf399ea147c3d3869d2d9a67dfdb6e0bfe7d858168effb0e2b54d718c52d7c91e8a4c3862093d485280280bc42c64ce6273ec9be5abef94012b3c828d4a701a4ac5807c0acce308f16feba96526ca56ffa4e55ba9f49e3368171406644edb748c6c0087d45f9ccf50a3e1e9c34e96cd33efedb705ff3ec2c0b1de845315491d4f828b5b5de851495bb349d15c4b293e5a1f202655caecc4e2cf0668a1cf09e094bf6af40262d0e996589cadb88be4add63141b4022628c8c022e52b31335ca81b03fc5ba46360043878a2ae79a506524dfba857a99bc6eac82f94b5a7a588956f94a8ecfbfc9467e7e2828bb790be4ebb465809f90277093362a5022731adb9650fb29590a649ffc51320b7d862c719592a5f90b3778a180ab3714792965a2983049fc546d3154add231b00211a3ac1a3c109254e6c804d6a8c8d4e39b17949642c2c73b9ad854ccb33b0a476017593cd85b4a27bc92bea4cbf559d89d6095571306acc4c26f080c7c50a279514a740a5751345c8b2126f5ed5c84f26efc48a09e4daf9461d318f296451384541a6a380ab486abf95d017cb5b748c6c008468eb068f04249539b20135aa323538e6c5c4c5d914aeaab6ef14d428edb286d82cee4deac61f49cf2452793020806f27582555c4c550a8d89d09d5e01495b41102afabad1c4f9147854a1eef58f94971a0c32a07ea96455cf5d7e4af349746165ca0b722dc41a9965de13313edd231b0020d413b0a3b920e4006bbf8cc74c73a0251972522bd02bdb8aa92538bc0240a2177fff13863d5db275330b764cbc75abc9de545bb13214905c276b43a9e5288556d8ac831e6993f8d3b6c289599c6652c83d944a8d11d5515837f84e2bf79dfd859e309ba4b8301e89178c8a6c4b748c6c00906c51c21028c26631cb53989534b8f3e3a6146235a0b704751d957f2e75f28eea06224e61601a495790e86924276a1724c85eb844760b8460936d3f96121b5e0842557617724e7ae51f4a4cb93f213172037026f1883c04faaa74a4a31562b594d44284a2aa8f3e1457803cc44b37dcf61170aead90b748c6c00931508c81072a14c99d39354cb35abb1704635bf22bcbad55f6715f1186ca29e6740ce506c6811499d7634612d4fb50d2604d7d184a2ce830499dfaeac92edc7372274cab50252f6234ecaeb2043d144f93ef32990eb8c4554d8c648aebe63649662ab01c2dfa5c2e85e8d30dd8c276693a1907020cdb748c6c0090db22285037e3b751ccefa45534eaabad2619b8c1f4b84a188b95a4c5e8a2958890fc4f66e415c9865212912a8d984e25cbc62d849f48a5809a505cd0131489bfc27d05634254ca76e80b47760b61502f2cf72b418f684590c94bb8b768d07a179d50d5530bb0831064a9178b0d04749609ae9060b6b748c6c0091a8751d1059eb13b9ce898e3a34da59ca6621167608b7c4483395aa617bf2946fe6d44fa33478c98b134cf92b3d849f25e29b1884aa1ee0949a8da44c13260e5b2281c4c9745523a6a88b50e75ec951a48d0c2b66a0f6c5970b01d8b80bdd4a97bb78ae730f2738a8654402d40cf77e3ec9ac214e1bb748c6c015255d604e3bf114023dd245cde6606a7bf4b1844c08d24730bd02129fa34d3b4092fce66ec0d984af42d79d13632571b3957858a56e918d802a3d0775bc76ca44077b8992d4ccbe0cc4c162bb255ea4866803342457c5b4768097524cdab3d4715e85af3a26c64ae3672af0b14add231b0055e0adf4c9070dd9bef528b52fda5ccfc02abcf4ed244be68a5507d95cee94e50cf61c1a29cb7bb59d0c5f5b6e918d802b4e1172dc8e38f2307bb6ce538d4da38731620439b2264d317e63f5fb0eec7395d92e0d33e4f3cad7928ea9b748c6c015ae0e6b5e47bab780bdf46a4726a81a07a4b1243c67532e5e5b91fbcb47af39e260c8c69e4076216cb67f52dba4636009e0ae98b708d569489ba44761b2e51c966b4d613307c846bde1f4e276d80c18433c4952b30593b448e678f6c83fe766f8e430ca8a375d541f6af6258996dd231b004eb96439383f240534dc5912f55713d36b8a68d67b1041f9b45fe70d46b4f0c169515d15893dc87245a07c3441d197dc0721865451baeaa0fb58c9bed616e918d802763bc94ec206ae2ae6e432c532b8ec024d934ec8baca1039c88738836ee9260dfe5a1cac71362e923595ce520f850458390c32a28dd75507dac9ca62ffb748c6c0167d24200250cda1ae3e0401fd0677050844ac7cdb1bd206176e29e9acb7f234567bae291061a7751842fe99dba463600b5b3155412b4b028d9f561bf663437ffa4c57139b9ec91952559cf76880361a780aada49a889e6a8e8709e42dd231b005af0e81c095e89d832fb13ecf8da2c8bc742b9c1680e48f8c201c7be833394d44753c424ebbf905479e377c36e918d801d02f1714b089b448e514198184886fa47e8e8bb4736a312310013d44c5aa26b8655f36dd231b003aa1e5a8f62037c55aa4382d57d13bd06cb9d6bff8b8471bb52c07cba0f514da23b43e5ba463600757251fcac454bf49948f2aa71a28da87df3af0d96068efc1558cfab308a11b8761944b748c6c00ac9dcd40d219830381eed2c41435581bf2269662f018d535111f99d23663136fba8bdf6e918d8015c783b88a491c32353e7c393b26bc76fd3cd5d0c4dc1b131ed6c346900f666fcfbcb5edd231b002ba65f9f0494ab8c9e7d56a57d4d8315afd1aba189b83670c1dfe69d81cd7ce23dbe68dba4636004433febb27a18b44f8ebd78bd399657e98034dd6cc6c69e57e838e6325adbdba4636004420393b07b704296cee97729819bf8972135b3f7ff66bb8112cceb0ec635dba46360044108b1e27b704296cee97729819e3563e0361f3d9ba6d05e8758ee499a6cdba4636003c7d910bc74e276c28d8158db297c98ae3a2a99e90e2655fb0fb4a4f6c3925ba4636003cec4c308763c53e84db20ac89982a5328b2b72ae958678e08494a8a5959cdba4636003cec4c308763c53e84dbc040bc186a337f32bfafc3e0697d1841cabef2994dba4636003ead2396866fcddc64bcc639b91805768a72b63e44d25fa0c8064b9235b285ba4636003f366bae668285d2a8bf5fda979883c6be92c56770046210e3800be8d3904dba4636003f366bae6687581db8c0f0d5b818e1cc8cd2d4aaa78464bb4aaf8c3f716e15ba4636003c18830ca72a0e66a0bebe8e69959cc1196280ac78f25272af6e8a139be8c9509d2adb29e7a447e3803f2d96dd231b001e3eb646c39ceb80de607351e78af4d65329464615592a3c9b9aa52e5a0abcad4e8f2a15a6357bc1cef737ff6e918d800f1f5b2361ce75c06f3039a8f3c585a2d8cca5b225f295ac6e6432ac7ad2125a1d30488b4a07a318f1a2ce7db748c6c007c69c44c4df559ef49978ecbc12ecb0ebf05550af8509d772d4b1279c735922d21e4e242774fb887f4906d60f3cf44fb1da04ac363bbb6a4ec76da85180f7b3e7341e9693f4a3fe2ad9ec8639c0cc91ab82fdb20b9e767642a272a4c87aa2277114061ff923282964e4702da1e48febc6f2126ec57d4252ebfb476e918d800fa2aaccf9c1119c91335bb9d105e5bfce6cac02187293e4501fe253eee67e466116d7c86526fa6901d570191edca6e6e3bfd39b74798721fe0f1b0ad781f9f666e63e9a2fe30833e76f811484b2b824879b29c439fb00ec89e7e606919295f6923df3f3ea4933653f0944d41d592c62abac26a52d7084de6beb7edd231b001f1a7113137d567bd265e3b2f04bbb025421563298502777b15da4a1a5e1bc8c08250a10b3bbf912011298183d933bf6477ad2d170f30e43fc1e48c36f03fd3716907e56a3cd90b2162c2235d184b84b4bbc7488c210f6f91e2aa16024a542e904ae5060f4998c788e137e6063827968f7ee51f0114e4a55a49acdba4636003e54187d66fe23fac0cc27696d97714b6902ac3454e24f12a4b1494725eee9188599a6217652a944011b07387b09a1b68efd3054d1e67a850a3c93cfcc87fc1ddd98fd0e2951216d6c46846e79c4c096f067ed918aff85a23ed4134e496b72b209544f0fc93065fefb270e06d064fc346f0ca2d5c26e14bc35a89b748c6c00702ad467ccb63074317359ed0e2aced44f04e19cf9a8904f685690e03bcbe1f953481842e8b792c983d04f91403ddbb62f7aa746e58e8d6750ab73b70716a6c5b9d2fc4e420464942b31cd35ab7431bad6406139e5a02c278ffb3e28fae582045ba46360037a4cec4064e5df700b8417e3b153dbadd526bf818ea479697e6485f855bd0fabc7d7a21345c04e4bef571f0a1e9d80e18cf52add2f7671fc85c68fa544c561f5381a4a394e737d6f963c764d34854f9f0e44b20eb147db453a80b0a8e8f1814edd231b001bd2676203272efb805c20bf1d8a9edd6ea935fc0c7523cb4bf3242fc2ade87d5e3ebd109a2e02725f7ab8f850f4ec070c67a956e97bb38fe42e347d2a262b0fa9c0d251ca739beb7cb1e3b269a42a7cf8722590758a3eda29d40585474c11c7b6e918d800de933b10193977dc02e105f8ec54f6eb7549afe063a91e5a5f99217e156f43eaf1f5e884d1701392fbd5c7c287a76038633d4ab74bdd9c7f2171a3e95131587d4e06928e539cdf5be58f1d934d2153e7c3912c83ac51f6d14ea02c2a3a79e53db748c6c006f499d880c9cbbee017082fc762a7b75baa4d7f031d48f2d2fcc90bf0ab7a1f578faf44268b809c97deae3e143d3b01c319ea55ba5eece3f90b8d1f4a898ac3ea703494729ce6fadf2c78ec9a690a9f3e1c89641d628fb68a75016151d47a4145ba46360037a4cec4064e5df700b8417e3b153dbadd526bf818ea479697e6485f855bd0fabc7d7a21345c04e4bef571f0a1e9d80e18cf52add2f7671fc85c68fa544c561f5381a4a394e737d6f963c764d34854f9f0e44b20eb147db453a80b0a8ea819c5add231b001c0e62d683289c4fba5c4b1afe0a9bfee201367e7ebe23ce841b44318884f87dbb300c90a08cfcb25ffcac20513d57284c6ed63a297cd711632e596992c63058298cd310ca6b9c04cd2493b664dc267d72784d1085d123ba28b9a5fa4756aae4b6e918d800e07316b41944e27dd2e258d7f054dff71009b3f3f5f11e7420da218c4427c3edd98064850467e592ffe5610289eab9426376b1d14be6b88b1972cb4c963182c14c669886535ce02669249db326e133eb93c268842e891dd145cd2fd23abed152b748c6c0070398b5a0ca2713ee9712c6bf82a6ffb8804d9f9faf88f3a106d10c62213e1f6ecc032428233f2c97ff2b08144f55ca131bb58e8a5f35c458cb965a64b18c160a6334c4329ae701334924ed9937099f5c9e1344217448ee8a2e697e91d650962dba463600381cc5ad0651389f74b89635fc1537fdc4026cfcfd7c479d083688631109f0fb766019214119f964bff95840a27aae5098ddac7452f9ae22c65cb2d3258c60b05319a62194d738099a49276cc9b84cfae4f09a210ba2477451734bf48eb72b4eedd231b001c0e62d683289c4fba5c4b1afe0a9bfee201367e7ebe23ce841b44318884f87dbb300c90a08cfcb25ffcac20513d57284c6ed63a297cd711632e596992c63058298cd310ca6b9c04cd2493b664dc267d72784d1085d123ba28b9a5fa475b9d0a76e918d800e07316b41944e27dd2e258d7f054dff71009b3f3f5f11e7420da218c4427c3edd98064850467e592ffe5610289eab9426376b1d14be6b88b1972cb4c963182c14c669886535ce02669249db326e133eb93c268842e891dd145cd2fd23ad200c4b748c6c0062c42b410b395275114809d38a25a66bbca44f551c487ff1d2448efa2585d1c6c861e235d5f2d20678f9f1c0c8fd48c11678b6c5e2342ba2802b2e167b015970e3eb748c6c00638571860b4f1036e14a954ff625ef59cd24577e32988134225b0f1ff771e1cb3c716e367ed7074688d94390cb633b7416cbcf4462342ba2802b2e167b015970e3eb748c6c006305e1ddcb3952751148e2fd0325a66bbca451ff42ec8044d7618f0350a7c1c90269a8363bb0ba8684c2a6b8caece17d16af8e9e82342ba2802b2e167b015970e3eb748c6c0062f43ce04b404db1294973c91225b57577a453b081308089a5ce8f08e78581c9a73a74362ea1ef06839e27e0cb37042c16b93272c2342ba2802b2e167b015970e3e i⟩⟩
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
def select880 : ℕ → ℕ := Iris71.Certificate.entry 7 0x478f1e38e011e3c71c3a3c78e387478f1c70e8f1e3c78e3870e0000000011e3c78f1c70e1c3870e1d1e3c78f1c70e1c3870e1c3a3c78f1e38e1c3870e1c387478f1e3c71c38000000000000023c78f1e3c71c3870e1c3870e8f1e3c78f1c70e1c3870e1c387478f1e3c78e3870e1c3870e1c3a38e1c3870e1c3870e8e3870e1c3870e1d1a38e1c3870e1c3870e903870e1c3870e1c387478f1c70e1c0000000023c78f1c70e000000000023c78f1c70e000000000023c78f1c70e000000000000008f1e3c78e38700000000000000478f1e3c71c38000000000000023c78f1e38e1c38000000000000023c78f1e38e1c00000000000000000478f1e3c71c380000000000000004584fde391c380000000000000000000000458905f3b1e387000000000000000000000458701eba1c3870000000000000000000004584fde391c3870000000000000000000001a6ed59b15e3870e00000000000000000000000e1b3464c170e1c3870e1c0000000000000000d376acd8af1c3870000007000000000000000034ddab362bc70e1c000001c0000000000000000b8e343a3c78f1c70e000000000000478f1e38e1c0000000000008f1e3c71c380000000000011e3c78e3870000000000000000011e3c78e3870000000000000000011e3c78e3870000000000000000011e3c78e387000000000000000000000478f1e38e1c0000000000000000000011e3c78e3870000000000000000000001a3ecd8ae1c000000000000000000000000000068fb462bc70e000000000000000000000000001a3ed58af1c380000000000000000000000000068fad56387000000000000000000000000000000347d62a1c38000000000000000000000000000001a3eb150e1c000000000000000000000000000000d1b529c70e00000000000000000000000000000068da81c387000000000000000000000000000000346d40e1c38000000000000000000000000000001f4c8d00e1c000000000000000000000000000000fa5443870e00000000000000000000000000000068da4423870e0000000000000000000000000000006871f1c34d8e8f1e3c71c3800000000478f1e38e1c0000000023c78f1c70e0000000011e3c78e38700000000000000008f1e3c71c38000000000000000478f1e38e1c00000000000000023c78f1c70e000000000000008f1e3c71c38000000000000023c78f1c70e0000000000000034d592f1c3800000000000000d3566bc70e0000000000000034d59af1c3800000000000000d1b1c38000000000000000000000000346c70e0000000000000000000000000d1b1c3800000000000000000000000038387000000000000000000000000000e0e1c0000000000000000000000000038387000000000000000000000000000f8e1c380000000000000000000000000000f8e1c380000000000000000000000000000f8e1c380000000000000000000000000000d1b1c38700000000000000000000000000001a363870e0000000000000000000000000000346c70e0000000000000000000000000000007cf0e1c0000000000000000000000000000000003e7870e0000000000000000000000000000000001f3a3870000000000000000000000000000000000d191c3870e00000000000000000000000000000000000346470e1c0000000000000000000000000000000000038d181c387000000000000000000000000000000000000e2c509101c3870e00000000000000000000000000001c3870e2c549911e3870e1c0000000000000000700003870e1c3870e2c509101c3870e00000000000000003870e1c3870e1c3870f2c509101c3870e00000000000000003870e1c3870e1c3870e8f1e3c71c000000000000011e3c78e38000000000000023c78f1c70000000001d1e3c78e38700000000e8f1e3c71c38000000071c6ac970e000000000000000038e3564bc700000000000000001c71ab35e380000000000000000e347dab25c38000000001a3ed592f1c000000000d1f6acd78e00000000068da11c000000000d1b4238000000001a36847000000000383c70000000000070d8e00000000000e1b1c00000000001a1c00000000001a1c00000000001a1c00000000001f1c38000000001f1c38000000001f1c38000000001c1c00000000001c1c38000000001c1c3800000000171e3870000000000000b901c380000000000005c80e1c0000000000001a2c487080400000000000000000000000000000000000000003460a101818000000000000000000000000000000000000000068b121c28200000000000000000000000000000000000000000d1624384020000000000000000000000000000000000000000992a54a952a54a952a54a952a54a952a54a952a54c952a54a952a54a952a54a952a54a952a54a952a64a952a54a952a54a952a54a952a54a952a54a953254a952a54a952a54a952a54a952a54a952a54a992a54a952a54a952a54a952a54a952a54a952a54c952a54a952a54a952a54a952a54a952a54a952a64a952a54a952a54a952a54a952a54a952a54a953254a952a54a952a54a952a54a952a54a952a54a992a54a952a54a952a54a952a54a952a54a952a54c952a54a952a54a952a54a952a54a952a54a952e64a952a54a952a54a952a54a952a54a952a54a973254a952a54a952a54a952a54a952a54a952a54ad59f2e3c37eedbb35a9d19f3a6ebd5a7364c582f5cb562ad2a13a6ebd5a32e3c37eedbb35ea519f3a6ebd59f2e3c37eedbb35a9d19f3a6eb
theorem outside880 : Outside catalog880 17194 1000 73 = true := by decide +kernel
theorem verified880 : book880.certified catalog880 17194 1000 select880 = true := by decide +kernel
end Iris71.Geo.Radial
end
end
