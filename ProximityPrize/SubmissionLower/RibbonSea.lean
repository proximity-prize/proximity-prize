import ProximityPrize.SubmissionLower.RevisedSky081
import ProximityPrize.SubmissionLower.RevisedMoves
import ProximityPrize.SubmissionLower.LinesPhysical7112
import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.RibbonPort
import ProximityPrize.SubmissionLower.RevisedGates
set_option linter.all false
set_option Elab.async false

section AgMerge_RibbonTiny
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

/- QuartzAxis -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzCast -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzLocal -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzChoose -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzQuadratic -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
    (hc : Counts g Γ H) : Γ.card ≤ 4286 * seedDegree H + 23 := by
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
end Quartz72
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyLineLaw -/
section
noncomputable section
namespace Quartz72
open MvPolynomial
open scoped Classical
def OnLine (H : Law) {T : Type} [Field T] (ρ : Law →+* T) : Prop :=
  ∃ c b : T, ρ (MvPolynomial.X 1) = c * ρ (MvPolynomial.X 0) + b ∧
    ∀ u : T, eval₂Hom (ρ.comp MvPolynomial.C) ![u, c*u+b, ρ (MvPolynomial.X 2), ρ (MvPolynomial.X 3)] H = 0
def LineLaw : Prop :=
  ∀ {H : Law}, Irreducible H → jetDegree H = 5 → degreeOf 1 H = 3 →
    degreeOf 2 H ≤ 11000 →
    ∃ R : Law, ¬H ∣ R ∧ degreeOf 1 R ≤ 20 ∧ degreeOf 2 R ≤ 1000000 ∧
      ∀ {T : Type} [Field T] (ρ : Law →+* T), OnLine H ρ → ρ R = 0
end Quartz72
end
end

/- QuartzTinyBoard -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
structure Board where
  d : ℕ
  y : ℕ
  B : ℕ
  w : ℕ
  need : I → ℕ
namespace Board
variable (p : Board)
def regular : Prop := p.d ≤ p.B ∧ p.y ≤ p.w
def fullFee := ∑ i, area p.B p.w (p.need i)
def subFee (q : I → ℕ) := ∑ i, area (p.B-p.d) (p.w-p.y) (p.need i-q i)
end Board
end Tiny
variable {d y B w S h m n : ℕ} {P Q : Panel}
theorem strip_product_flex (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y) (hl : d ≤ B)
    (hw : y ≤ w) (hq : Q ∈ strip (B-d) (w-y) (S-degreeOf 3 P-B+(B-d)))
    (hs : degreeOf 3 P + B ≤ S) : P*Q ∈ strip B w S := by
  by_cases hn : Q = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₃⟩ := strip_caps hq hn
  exact strip_of ((weightedTotalDegree_mul_le ..).trans
      (show jdeg P+jdeg Q ≤ B by omega))
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable (A : Frame)
abbrev Small_flex (P : Panel) (d y B w S m n : ℕ) :=
  Local (B-d) (w-y) (S-degreeOf 3 P-B) (m-n)
def multiplier_flex (P : Panel) (d y B w S m n : ℕ) : (Small_flex P d y B w S m n → L) →ₗ[L] Panel :=
  mix A.restore
theorem multiplier_flex_room (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y) (hl : d ≤ B)
    (hw : y ≤ w) (f : Small_flex P d y B w S m n → L) :
    P*A.multiplier_flex P d y B w S m n f ∈ strip B w S := by
  rw [multiplier_flex,mix_apply,Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm]
  have hi := i.hk
  exact Submodule.smul_mem _ _ (strip_product_flex hu hv hl hw
    (A.reverse.move_strip i.base_mem) (by omega))
theorem multiplier_flex_test (h : xVar^n ∣ A.shift P) (hn : ¬xVar^(n+1) ∣ A.shift P)
    {f : Small_flex P d y B w S m n → L}
    (hz : trim m (A.shift (P*A.multiplier_flex P d y B w S m n f)) = 0) : f = 0 := by
  rw [map_mul,trim_zero] at hz
  have hd := divide_product h hn hz
  simp only [multiplier_flex,mix_apply,map_sum,map_smul,A.shift_restore] at hd
  exact funext (Slot.out_test hd)
end Frame
open Module
namespace Tiny
namespace Board
variable (p : Board) (P : Panel) (A : I → Frame) (q : I → ℕ) (S : ℕ)
abbrev Extra := (i : I) → Frame.Small_flex P p.d p.y p.B p.w S (p.need i) (q i) → L
abbrev Report := (i : I) → hub p.B p.w (S+p.B) (p.need i)
theorem extra_rank : finrank L (p.Extra P q S) = (S-degreeOf 3 P-p.B)*p.subFee q := by
  rw [finrank_pi_fintype,subFee,mul_sum]
  exact sum_congr rfl fun i _ => (finrank_pi L).trans (Slot.local_card ..)
theorem report_rank : finrank L (p.Report S) ≤ (S+p.B)*p.fullFee := by
  let _ : ∀ i : I, Module.Free L (hub p.B p.w (S+p.B) (p.need i)) := fun _ => by infer_instance
  rw [finrank_pi_fintype,fullFee,mul_sum]
  exact sum_le_sum fun i _ => hub_rank ..
end Board
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyGate -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
namespace Board
variable (p : Board) (P : Panel) (A : I → Frame) (q : I → ℕ) (S h : ℕ)
abbrev Grid := (box p.B p.w S h) × (p.Extra P q S)
def adjust (i : I) : p.Grid P q S h →ₗ[L] Panel :=
  ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
    (LinearMap.mulLeft L P).comp
      (((A i).multiplier_flex P p.d p.y p.B p.w S (p.need i) (q i)).comp
        ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate (i : I) : p.Grid P q S h →ₗ[L] Panel ⧸ curtain (p.need i) :=
  (trim _).comp ((A i).shift.toLinearMap.comp (p.adjust P A q S h i))
theorem gate_value (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x =
      trim (p.need i) ((A i).shift
        (x.1.val-P*(A i).multiplier_flex P p.d p.y p.B p.w S (p.need i) (q i) (x.2 i))) := rfl
variable {p P q A S h}
theorem gate_room (hp : p.regular) (hu : jdeg P ≤ p.d) (hv : degreeOf 1 P ≤ p.y)
    (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x ∈ hub p.B p.w (S+p.B) (p.need i) := by
  rw [gate_value]
  exact (A i).shift_room (Submodule.sub_mem _ (box_strip x.1.property)
    ((A i).multiplier_flex_room hu hv hp.1 hp.2 (x.2 i))) _
def gridMap (hp : p.regular) (hu : jdeg P ≤ p.d) (hv : degreeOf 1 P ≤ p.y) (A : I → Frame)
    (q : I → ℕ) (S h : ℕ) : p.Grid P q S h →ₗ[L] p.Report S :=
  LinearMap.pi fun i => (p.gate P A q S h i).codRestrict _ (gate_room hp hu hv i)
theorem gate_zero {hp : p.regular} {hu : jdeg P ≤ p.d} {hv : degreeOf 1 P ≤ p.y}
    {x : p.Grid P q S h} (hx : gridMap hp hu hv A q S h x = 0) (i : I) :
    p.gate P A q S h i x = 0 := congrArg Subtype.val (congrFun hx i)
theorem gate_test (hh : Exact A P q) {hp : p.regular} {hu : jdeg P ≤ p.d}
    {hv : degreeOf 1 P ≤ p.y} (f : p.Extra P q S)
    (hx : gridMap hp hu hv A q S h (0,f) = 0) : f = 0 := by
  funext i
  have he := gate_zero hx i
  rw [gate_value] at he
  apply (A i).multiplier_flex_test (hh.vanish i) (hh.exactOrder i)
  simpa only [Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end Board
open Module
variable {P Q : Panel} {B w S h E : ℕ} {p : Board} {A : I → Frame} {q : I → ℕ}
instance (p : Board) (S : ℕ) : Module.Finite L (p.Report S) := by
  unfold Board.Report
  infer_instance
instance (P : Panel) (p : Board) (q : I → ℕ) (S : ℕ) : Module.Finite L (p.Extra P q S) := by
  unfold Board.Extra
  infer_instance
theorem fit_rank_flex (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
      finrank L (p.Report S) < S*layers p.B p.w h + finrank L (p.Extra P q S) := by
  rw [hu,hv,p.extra_rank]
  exact lt_of_le_of_lt (Nat.add_le_add_left (p.report_rank S) _) hc
theorem fit_grid_flex (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q : box p.B p.w S h, ∃ f : p.Extra P q S,
      Board.gridMap hp hu.le hv.le A q S h (Q,f) = 0 ∧ ¬P ∣ Q.val :=
  escape (B := p.B) (w := p.w) (S := S) (h := h)
    (M := p.Extra P q S) (N := p.Report S) (Board.gridMap hp hu.le hv.le A q S h) hn
    (Board.gate_test hh (hp := hp) (hu := hu.le) (hv := hv.le)) (fit_rank_flex hu hv hc)
def trained_flex (A : I → Frame) (q : I → ℕ) (p : Board) (P Q : Panel) : Prop :=
  ∀ i, ∃ M : Panel, xVar^(p.need i) ∣ (A i).shift (Q-P*M)
theorem train_flex (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q ∈ box p.B p.w S h, ¬P ∣ Q ∧ trained_flex A q p P Q := by
  obtain ⟨Q,f,hf,hnd⟩ := fit_grid_flex hp hn hu hv hh hc
  refine ⟨Q,Q.property,hnd,fun i => ?_⟩
  have hz := Board.gate_zero (x := (Q,f)) (hp := hp) (hu := hu.le) (hv := hv.le) hf i
  rw [Board.gate_value,trim_zero] at hz
  exact ⟨(A i).multiplier_flex P p.d p.y p.B p.w S (p.need i) (q i) (f i),hz⟩
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyParts -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {i : Fin 4} {F : Panel} {n : ℕ} {d : Fin 4 →₀ ℕ}
def parts (i : Fin 4) : Panel →ₐ[L] Polynomial Panel :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem parts_free (hw : degreeOf i F = 0) : parts i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(parts i).toRingHom)
    (f₂:=(Polynomial.C : Panel →+* Polynomial Panel)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (parts i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change parts i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [parts,aeval_X,ite_eq_right h]
theorem parts_at (i : Fin 4) (F : Panel) :
    (parts i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,parts,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem parts_mono (i : Fin 4) (d : Fin 4 →₀ ℕ) (c : L) :
    parts i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,parts_free hw,map_pow,parts,aeval_X,ite_eq_left rfl]
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → Polynomial Panel) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem parts_support (h : d ∈ ((parts i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem parts_clean (i : Fin 4) (F : Panel) (n : ℕ) :
    degreeOf i ((parts i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := parts_support hd
  exact Finsupp.erase_same.le
theorem parts_degree (i : Fin 4) (F : Panel) : (parts i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := parts_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
theorem parts_other (F : Panel) (i e : Fin 4) (n : ℕ) :
    degreeOf e ((parts i F).coeff n) ≤ degreeOf e F := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨f,hf,_,rfl⟩ := parts_support hd
  by_cases h : e = i
  · rw [h,Finsupp.erase_same]; omega
  rw [Finsupp.erase_ne h]
  exact monomial_le_degreeOf e hf
theorem parts_nonzero {F : Panel} {i : Fin 4} (h : F ≠ 0) :
    ∃ n, (parts i F).coeff n ≠ 0 := by
  by_contra! hh
  have he : parts i F = 0 := by apply Polynomial.ext; intro n; simp only [hh,Polynomial.coeff_zero]
  exact h ((parts_at i F).symm.trans (by rw [he,Polynomial.eval_zero]))
theorem parts_add (F G : Panel) (i : Fin 4) (n : ℕ) :
    (parts i (F+G)).coeff n = (parts i F).coeff n + (parts i G).coeff n := by
  rw [map_add,Polynomial.coeff_add]
theorem parts_mul {G : Panel} (F : Panel) (h : degreeOf i G = 0) (n : ℕ) :
    (parts i (F*G)).coeff n = (parts i F).coeff n * G := by
  rw [map_mul,parts_free h,Polynomial.coeff_mul_C]
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyMatrix -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
abbrev Cells (w y : ℕ) := Fin w ⊕ Fin y
def spin (P Q : Panel) (i : Cells w y) : Panel :=
  match i with
  | .inl a => vVar^a.val*P
  | .inr a => vVar^a.val*Q
def ix (i : Cells w y) := (finSumFinEquiv i).val
def mat (P Q : Panel) (w y : ℕ) : Matrix (Cells w y) (Cells w y) Panel :=
  Matrix.of fun i j => (parts 1 (spin P Q i)).coeff (ix j)
theorem entry (i j : Cells w y) :
    mat P Q w y i j = (parts 1 (spin P Q i)).coeff (ix j) := rfl
theorem rank_v (P : Panel) (n : ℕ) : degreeOf 1 (vVar^n*P) ≤ n+degreeOf 1 P := by
  refine (degreeOf_mul_le ..).trans ?_
  refine Nat.add_le_add_right ((degreeOf_pow_le ..).trans ?_) _
  simp [vVar]
theorem short (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (parts 1 (spin P Q i)).natDegree < w+y := by
  refine lt_of_le_of_lt (parts_degree ..) ?_
  cases i with
  | inl a => exact lt_of_le_of_lt (rank_v ..) (by omega)
  | inr a => exact lt_of_le_of_lt (rank_v ..) (by omega)
theorem write_row (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (∑ j : Cells w y, mat P Q w y i j * vVar^(ix j)) = spin P Q i := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' (parts 1 (spin P Q i)) (short hp hq i)
  have he := congrArg (Polynomial.eval vVar) hh
  rw [parts_at] at he
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] at he
  rw [← Fin.sum_univ_eq_sum_range] at he
  rw [← Equiv.sum_comp finSumFinEquiv] at he
  exact he.symm
theorem dependence (hd : (mat P Q w y).det = 0) :
    ∃ u : Cells w y → Panel, u ≠ 0 ∧ (∀ i, degreeOf 1 (u i) = 0) ∧
      u ᵥ* mat P Q w y = 0 := by
  obtain ⟨z,hz,hz'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  obtain ⟨n,hn⟩ := parts_nonzero (i := 1) hi
  refine ⟨fun j => (parts 1 (z j)).coeff n,fun h => hn (congrFun h i),
    fun _ => parts_clean ..,?_⟩
  ext j : 1
  have ht := congrArg (fun f => (parts 1 f).coeff n) (congrFun hz' j)
  simp only [vecMul,dotProduct,Pi.zero_apply,map_sum,slot_sum,map_zero,Polynomial.coeff_zero] at ht ⊢
  rw [← ht]
  exact sum_congr rfl fun k _ => (parts_mul (z k) (parts_clean ..) n).symm
end Syl
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyInvert -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
def collapse (u : Fin n → Panel) := ∑ i, u i * vVar^i.val
theorem read_collapse {u : Fin n → Panel} (h : ∀ i, degreeOf 1 (u i) = 0)
    (j : Fin n) : (parts 1 (collapse u)).coeff j.val = u j := by
  rw [collapse,map_sum,slot_sum,sum_eq_single_of_mem j (mem_univ _)]
  · rw [map_mul,parts_free (h _),map_pow,vVar,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro i _ hi
  rw [map_mul,parts_free (h _),map_pow,vVar,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow]
  split
  next he => exact False.elim (hi (by omega))
  rfl
theorem collapse_zero {u : Fin n → Panel} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hh : collapse u = 0) (j : Fin n) : u j = 0 := by
  rw [← read_collapse h j,hh,map_zero,Polynomial.coeff_zero]
theorem collapse_degree {u : Fin n → Panel} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hn : 0 < n) : degreeOf 1 (collapse u) < n := by
  rw [collapse,degreeOf_eq_sup]
  apply lt_of_le_of_lt (b := n-1) _ (by omega)
  refine Finset.sup_le_iff.mpr fun t ht => ?_
  obtain ⟨i,_,hm⟩ := mem_biUnion.mp (support_sum ht)
  have he := rank_v (u i) i.val
  rw [mul_comm, h i] at he
  exact (monomial_le_degreeOf 1 hm).trans (by omega)
theorem det_ne (hi : Irreducible P) (hp : degreeOf 1 P = y) (hy : 0 < y)
    (hq : degreeOf 1 Q ≤ w) (hn : ¬P ∣ Q) : (mat P Q w y).det ≠ 0 := by
  intro hd
  obtain ⟨u,hu,hv,hm⟩ := dependence hd
  have h₀ : ∑ i, u i * spin P Q i = 0 := by
    simp_rw [← write_row hp.le hq,mul_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul]
    exact mul_eq_zero_of_left (congrFun hm j) _
  have he : collapse (u ∘ Sum.inl)*P + collapse (u ∘ Sum.inr)*Q = 0 := by
    rw [Fintype.sum_sum_type] at h₀
    simpa only [collapse,sum_mul,mul_assoc,Function.comp_apply,spin] using h₀
  have hl : P ∣ collapse (u ∘ Sum.inr)*Q := by
    rw [show collapse (u ∘ Sum.inr)*Q = -(collapse (u ∘ Sum.inl)*P) from
      eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_left ..)
  have hr := (irreducible_iff_prime.mp hi).dvd_or_dvd hl |>.resolve_right hn
  have h₂ (i : Fin y) : degreeOf 1 ((u ∘ Sum.inr) i) = 0 := hv _
  have hz : collapse (u ∘ Sum.inr) = 0 := by
    by_contra h
    have hh : degreeOf 1 P ≤ degreeOf 1 (collapse (u ∘ Sum.inr)) := by
      obtain ⟨G,hG⟩ := hr
      rw [hG] at h ⊢
      rw [degreeOf_mul_eq hi.ne_zero (right_ne_zero_of_mul h)]
      omega
    rw [hp] at hh
    exact (collapse_degree h₂ hy).not_ge hh
  rw [hz,zero_mul,add_zero] at he
  have hz' := (mul_eq_zero.mp he).resolve_right hi.ne_zero
  exact hu (funext fun i => by
    cases i with
    | inl j => exact collapse_zero (u := u ∘ Sum.inl) (fun _ => hv _) hz' j
    | inr j => exact collapse_zero h₂ hz j)
end Syl
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyWitness -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
theorem det_zero {R : Type} [CommRing R] [IsDomain R] (f : Panel →+* R)
    (hy : 0 < y) (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (h₀ : f P = 0)
    (h₁ : f Q = 0) : f (mat P Q w y).det = 0 := by
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun j => f vVar ^ ix j,?_,?_⟩
  · intro he
    have hh := congrFun he (finSumFinEquiv.symm ⟨0,by omega⟩)
    simp [ix] at hh
  ext i : 1
  have hz := congrArg f (write_row hp hq i)
  have hs : f (spin P Q i) = 0 := by cases i <;> simp [spin,h₀,h₁]
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.zero_apply,
      map_sum,map_mul,map_pow,hs] at hz
  exact hz
def raw (P Q : Panel) (i : Cells w y) : Panel := Sum.elim (fun _ => P) (fun _ => Q) i
def tilt (i : Cells w y) : ℕ := Sum.elim Fin.val Fin.val i
theorem spin_eq (i : Cells w y) : spin P Q i = vVar^(tilt i) * raw P Q i := by
  cases i <;> rfl
theorem entry_bound (i j : Cells w y) (hh : mat P Q w y i j ≠ 0) :
    degreeOf 0 (mat P Q w y i j) + ix j ≤ jdeg (raw P Q i) + tilt i := by
  rw [entry,spin_eq] at hh ⊢
  obtain ⟨d,hd⟩ := support_nonempty.mpr hh
  obtain ⟨g,hg,he,_⟩ := parts_support hd
  have hs : jdeg (vVar^(tilt i)*raw P Q i) ≤ jdeg (raw P Q i) + tilt i := by
    unfold jdeg
    refine (weightedTotalDegree_mul_le ..).trans ?_
    refine (Nat.add_le_add_right (weightedTotalDegree_pow_le ..) _).trans ?_
    rw [vVar,wt_var]
    simp [Nat.add_comm]
  have hl := (jdeg_index hg).trans hs
  have hU : degreeOf 0 ((parts 1 (vVar^(tilt i)*raw P Q i)).coeff (ix j)) ≤
      jdeg (raw P Q i) + tilt i - ix j := by
    apply degreeOf_le_iff.mpr
    intro e he'
    obtain ⟨b,hb,hm,rfl⟩ := parts_support he'
    rw [Finsupp.erase_ne (by decide : (0 : Fin 4) ≠ 1)]
    have := (jdeg_index hb).trans hs
    omega
  omega
theorem seed_bound (i j : Cells w y) :
    degreeOf 3 (mat P Q w y i j) ≤ degreeOf 3 (raw P Q i) := by
  rw [entry,spin_eq]
  refine (parts_other ..).trans ((degreeOf_mul_le ..).trans ?_)
  refine (Nat.add_le_add_right (degreeOf_pow_le ..) _).trans ?_
  simp [vVar,degreeOf_X_of_ne]
end Syl
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyDet -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
variable {i : Fin 4} {B J : ℕ}
theorem term_degree (h : ∀ σ : Equiv.Perm (Cells w y),
    (∀ j, mat P Q w y (σ j) j ≠ 0) → ∑ j, degreeOf i (mat P Q w y (σ j) j) ≤ n) :
    degreeOf i (mat P Q w y).det ≤ n := by
  rw [Matrix.det_apply']
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun σ _ => ?_)
  by_cases hh : ∀ j, mat P Q w y (σ j) j ≠ 0
  · refine (degreeOf_mul_le ..).trans ?_
    rw [← map_intCast (MvPolynomial.C : L →+* Panel),degreeOf_C,zero_add]
    exact (degreeOf_prod_le ..).trans (h σ hh)
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  rw [prod_eq_zero (f := fun i => mat P Q w y (σ i) i) (mem_univ j) hj,mul_zero,degreeOf_zero]
  exact Nat.zero_le _
theorem weight (w y : ℕ) : ∑ i : Cells w y, ix i = (∑ i : Cells w y, tilt i) + y*w := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [ix,tilt,sum_add_distrib]
  ring
theorem term_raw (c : Panel → ℕ) (P Q : Panel) (w y : ℕ) :
    ∑ i : Cells w y, c (raw P Q i) = w*c P + y*c Q := by
  rw [Fintype.sum_sum_type]
  simp [raw]
theorem degree_U (hp : jdeg P = d) (hq : jdeg Q ≤ B) (hy : y ≤ d) :
    degreeOf 0 (mat P Q w y).det ≤ y*B+(d-y)*w := by
  refine term_degree fun σ hs => ?_
  have hh := sum_le_sum (s := (univ : Finset (Cells w y))) fun j _ => entry_bound _ _ (hs j)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun i => jdeg (raw P Q i)),
    Equiv.sum_comp σ tilt,weight,term_raw jdeg,hp] at hh
  rw [Nat.sub_mul]
  have hm := Nat.mul_le_mul_right w hy
  rw [Nat.mul_comm w d] at hh
  have := Nat.mul_le_mul_left y hq
  omega
theorem degree_V (P Q : Panel) (w y : ℕ) : degreeOf 1 (mat P Q w y).det = 0 := by
  refine Nat.eq_zero_of_le_zero (term_degree fun σ _ => ?_)
  simp only [entry,parts_clean,sum_const_zero,le_refl]
theorem degree_Z (hp : degreeOf 3 P ≤ n) (hq : degreeOf 3 Q ≤ m) :
    degreeOf 3 (mat P Q w y).det ≤ y*m+w*n := by
  refine term_degree fun σ _ => ?_
  have hh := sum_le_sum (s := (univ : Finset (Cells w y))) fun j _ =>
    seed_bound (P := P) (Q := Q) (σ j) j
  rw [Equiv.sum_comp σ (fun i => degreeOf 3 (raw P Q i)),term_raw] at hh
  rw [Nat.add_comm]
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_left w hp) (Nat.mul_le_mul_left y hq))
end Syl
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyReach -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
theorem sum_const_push {ι : Type} [Fintype ι] (hc : Fintype.card ι = sites) (n : ℕ) :
    ∑ _ : ι, n = sites*n := by
  rw [sum_const,smul_eq_mul,card_univ,hc]
theorem at_hit (ha : Function.Injective fun i => (A i).α)
    {F : Polynomial L} {z : L} (hf : F.natDegree ≤ d₀)
    (hh : target ≤ score A F z) (hx : ht Q < m*target)
    (hn : ∀ i, (A i).hit F z → (Polynomial.X - Polynomial.C (A i).α)^m ∣ sample F z Q) :
    sample F z Q = 0 := by
  by_contra h
  have hc := degree_floor ha hf h (fun i => if (A i).hit F z then m else 0) (by
    intro i
    split
    · exact hn i (by assumption)
    rw [pow_zero]; exact one_dvd _)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm] at hc
  exact hx.not_ge ((Nat.mul_le_mul_left _ hh).trans hc)
def savings (q : I → ℕ) (d y B w m : ℕ) :=
  ∑ i, area (B-d) (w-y) (m-q i)
def budget (P : Panel) (q : I → ℕ) (d y B w m S : ℕ) :=
    (S-degreeOf 3 P)*layers (B-d) (w-y) (m*target-ht P) + (S+B)*(sites*area B w m) <
      S*layers B w (m*target) + (S-degreeOf 3 P-B)*savings q d y B w m
theorem reach (hg : GridData A f Γ) (hi : Irreducible P) (hu : jdeg P = d)
    (hv : degreeOf 1 P = y) (hy : 0 < y) (hh : Exact A P q) (hz : Solves f Γ P)
    (he : degreeOf 3 P ≤ E) (hB : d ≤ B) (hw : y ≤ w)
    (hn : 2 ≤ y*B+(d-y)*w) (hd : y*B+(d-y)*w ≤ 448)
    (hc : budget P q d y B w m S) :
    let n := y*B+(d-y)*w
    let c := y*S+w*E+n
    10000*Γ.card ≤ 10000*n + 10000*c + 89000*(n-1)*c := by
  let p : Board := ⟨d,y,B,w,fun _ => m⟩
  have hp : p.regular := ⟨hB,hw⟩
  have hfull : p.fullFee = sites*area B w m := by
    simp only [p,Board.fullFee]
    exact sum_const_push (ι := I) (by rw [IRSProfile.card_index]) (area B w m)
  unfold budget at hc
  rw [← hfull] at hc
  simp only [savings,p,Board.fullFee] at hc
  obtain ⟨Q,hQ,hnd,hq⟩ := train_flex (S := S) (h := m*target) hp hi.ne_zero hu hv hh hc
  have hne : Q ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz',hx⟩ := box_caps hQ hne
  have hxy := degree1 P
  rw [hv,hu] at hxy
  refine hg.values (Subset.refl _) (Syl.det_ne hi hv hy h₁ hnd) (Syl.degree_V ..)
    (Syl.degree_U hu h₀ hxy) (Syl.degree_Z he hz'.le) hn hd ?_
  intro z h
  refine Syl.det_zero _ hy hv.le h₁ (hz _ h)
    (at_hit hg.injective (hg.degree _ h) (hg.hits _ h) hx ?_)
  intro i hh
  obtain ⟨M,hM⟩ := hq i
  have ht := (A i).contact_at hh hM
  rw [map_sub,map_mul,hz _ h,zero_mul,sub_zero] at ht
  exact ht
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyOrigin -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {l r j k a : ℕ} {D : Submodule L Panel}
theorem origin_step (hj : j ≤ r) (hr : r < l) (a k : ℕ) :
    origin l r j a k = origin l (r+1) j (a+1) k - origin l (r+1) (j+1) a k := by
  have h : uVar^(l-r) = uVar^(l-(r+1))*uVar := by rw [← pow_succ]; congr 1; omega
  unfold origin
  rw [h,pow_succ xVar,show r+1-j=r-j+1 by omega,
    show r+1-(j+1)=r-j by omega,pow_succ vVar,pow_succ (xVar*vVar-uVar)]
  ring
theorem origin_in (hc : ∀ l ≤ B, ∀ j ≤ min l w, ∀ a k, k < S →
      origin l (min l w) j a k ∈ D)
    (hl : l ≤ B) (hj : j ≤ r) (hr : r ≤ min l w) (hk : k < S) (a : ℕ) :
    origin l r j a k ∈ D := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction n generalizing j r a with
  | zero =>
    simp only [add_zero] at hn
    subst r
    exact hc _ hl _ hj _ _ hk
  | succ n ih =>
    have hb : r < l := by omega
    rw [origin_step hj hb]
    exact Submodule.sub_mem _ (ih (by omega : j ≤ r+1) _ (by omega))
      (ih (by omega : j+1 ≤ r+1) _ (by omega))
theorem all_in (hc : ∀ l ≤ B, ∀ j ≤ min l w, ∀ a k, k < S →
      origin l (min l w) j a k ∈ D)
    (hp : P ∈ strip B w S) : P ∈ D := by
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  obtain ⟨hl,hj,hk⟩ := mem_strip.mp hp e he
  have hm := origin_in hc hl (Nat.zero_le _) (le_min (Nat.le_add_left ..) hj) hk (e 2)
  have hi : monomial e (P.coeff e) = P.coeff e • origin (e 0+e 1) (e 1) 0 (e 2) (e 3) := by
    rw [monomial4,smul_eq_C_mul,origin,pow_zero,Nat.add_sub_cancel,Nat.sub_zero]
    ring
  rw [hi]
  exact Submodule.smul_mem _ _ hm
theorem origin_rule (hu : jdeg P ≤ B) (hv : degreeOf 1 P ≤ w) (hh : xVar^m ∣ scale P)
    (hc : ∀ l ≤ B, ∀ j ≤ min l w, ∀ a k, m ≤ a+(l-min l w)+2*j →
      origin l (min l w) j a k ∈ D) : P ∈ D := by
  let S := degreeOf 3 P+1
  let F := mix (Slot.base : Local B w S m → Panel)
  let W := D ⊓ (curtain m).comap scale.toLinearMap
  have hm : P ∈ W ⊔ LinearMap.range F := by
    refine all_in ?_ (strip_of hu hv (Nat.lt_succ_self _))
    intro l hl j hj a k hk
    by_cases ha : a < spanAt w m l j
    · exact Submodule.mem_sup_right (in_mix _ (⟨l,j,a,k,hl,hj,ha,hk⟩ : Local B w S m))
    have hx : m ≤ a+(l-min l w)+2*j := by unfold spanAt at ha; omega
    apply Submodule.mem_sup_left
    refine ⟨hc _ hl _ hj _ _ hx,mem_curtain.mpr ?_⟩
    rw [AlgHom.toLinearMap_apply,scale_origin,wave]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow _ hx) _) _) _) _
  obtain ⟨R,hR,_,⟨f,rfl⟩,he⟩ := Submodule.mem_sup.mp hm
  have hr : xVar^m ∣ scale R := mem_curtain.mp hR.2
  have hd := dvd_sub hh hr
  rw [← map_sub,← he,add_sub_cancel_left] at hd
  simp only [F,mix_apply,map_sum,map_smul,Slot.scale_base] at hd
  have hf : f = 0 := funext (Slot.out_test hd)
  rw [← he,hf,map_zero,add_zero]
  exact hR.1
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyOrders -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {e : Exp} {l r j k a n : ℕ}
theorem origin_weight (_hl : r ≤ l) (hd : e ∈ (origin l r j a k).support) :
    e 0 + e 2 = a+(l-r)+j := by
  let b : Fin 4 → ℕ := ![1,0,1,0]
  have h (i : Fin 4) : IsWeightedHomogeneous b (MvPolynomial.X i : Panel) (b i) :=
    isWeightedHomogeneous_X ..
  have h₀ : IsWeightedHomogeneous b (xVar*vVar-uVar) 1 :=
    ((h 2).mul (h 1)).sub (h 0)
  have ht := (((((h 2).pow a).mul ((h 3).pow k)).mul (h₀.pow j)).mul
    ((h 0).pow (l-r))).mul ((h 1).pow (r-j))
  have he := ht (mem_support_iff.mp hd)
  simp [b,exp_weight] at he
  omega
theorem origin_lower (_hl : l ≤ d) (hr : r = min l y) (hj : j ≤ r)
    (hh : m ≤ a+(l-r)+2*j) (hd : e ∈ (origin l r j a k).support) :
    m ≤ e 0+e 2+y ∧ m+e 1 ≤ e 0+2*e 2+y := by
  have hw := origin_weight (show r ≤ l by omega) hd
  have hJ := origin_wt ![1,1,0,0] l r j a k
  change jdeg _ ≤ _ at hJ
  have h₁ := (jdeg_index hd).trans hJ
  simp at h₁
  omega
theorem shift_lower (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (h : xVar^m ∣ scale P) (he : e ∈ P.support) :
    m ≤ e 0+e 2+y ∧ m+e 1 ≤ e 0+2*e 2+y := by
  let D := restrictSupport L {e : Exp | m ≤ e 0+e 2+y ∧ m+e 1 ≤ e 0+2*e 2+y}
  have hp : P ∈ D := by
    refine origin_rule hu hv h ?_
    intro l hl j hj a k hh
    unfold D
    rw [mem_restrictSupport_iff]
    exact fun {_} hd => origin_lower hl rfl hj hh hd
  unfold D at hp
  rw [mem_restrictSupport_iff] at hp
  exact hp he
def cost (a y m : ℕ) := max ((m+1-a)/2) (m-a-y)
theorem cost_le (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (h : xVar^m ∣ scale P) (he : e ∈ P.support) (ha : e 0 = a) (hy : e 1 = y) :
    cost a y m ≤ e 2 := by
  obtain ⟨h₀,h₁⟩ := shift_lower hu hv h he
  unfold cost
  omega
theorem residue_order (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (h : xVar^m ∣ scale P) (he : e ∈ P.support) (hz : e 2 = 0) :
    m+2*e 1 ≤ d+y ∧ m ≤ e 0+y := by
  have := shift_lower hu hv h he
  have := (jdeg_index he).trans hu
  omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyLead -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {i : Fin 4} {a : ℕ} {e : Exp}
theorem parts_at_exp (i : Fin 4) (he : e ∈ P.support) :
    ((parts i P).coeff (e i)).coeff (e.erase i) = P.coeff e := by
  conv_lhs => rw [as_sum P,map_sum,slot_sum,coeff_sum]
  rw [sum_eq_single_of_mem e he]
  · rw [parts_mono,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl]
  intro t _ ht
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    intro hh
    apply ht
    ext j
    by_cases hj : j = i
    · subst j;exact h.symm
    simpa only [Finsupp.erase_ne hj] using DFunLike.congr_fun hh j
  rfl
theorem part_exists (i : Fin 4) (hn : P ≠ 0) :
    ((parts i P).coeff (degreeOf i P)) ≠ 0 := by
  obtain ⟨e,he,hw⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hn)
    (fun d => d i)
  rw [degreeOf_eq_sup,hw]
  intro h
  apply mem_support_iff.mp he
  rw [← parts_at_exp i he,h]
  rfl
theorem parts_degree_exact (i : Fin 4) (hn : P ≠ 0) :
    (parts i P).natDegree = degreeOf i P :=
  le_antisymm (parts_degree i P) (Polynomial.le_natDegree_of_ne_zero (part_exists i hn))
variable (R : Frame)
theorem parts_move_v (P : Panel) :
    parts 1 (R.move P) = (parts 1 P).map R.move.toRingHom := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [Frame.move_C,parts_free (degreeOf_C _ _),Polynomial.map_C]
           exact congrArg Polynomial.C (R.move_C c).symm
  | add P Q hP hQ => rw [map_add,map_add,map_add,Polynomial.map_add,hP,hQ]
  | mul_X P j hP =>
    rw [map_mul,map_mul,map_mul,Polynomial.map_mul,hP]
    congr 1
    fin_cases j <;> simp [parts,Frame.center,uVar,vVar,xVar,zVar]
theorem parts_move_u (P : Panel) :
    parts 0 (R.move P) = Polynomial.taylor R.center ((parts 0 P).map R.move.toRingHom) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [Frame.move_C,parts_free (degreeOf_C _ _),Polynomial.map_C,Polynomial.taylor_C]
           exact congrArg Polynomial.C (R.move_C c).symm
  | add P Q hP hQ => rw [map_add,map_add,map_add,Polynomial.map_add,map_add,hP,hQ]
  | mul_X P j hP =>
    rw [map_mul,map_mul,map_mul,Polynomial.map_mul,Polynomial.taylor_mul,hP]
    congr 1
    fin_cases j <;> simp [parts,Frame.center,uVar,vVar,xVar,zVar]
theorem part_move_top (hn : P ≠ 0) (ha : degreeOf 0 P = a) :
    (parts 0 (R.move P)).coeff a = R.move ((parts 0 P).coeff a) := by
  have hin : Function.Injective R.move.toRingHom := Function.LeftInverse.injective R.move_back
  have hd := (Polynomial.natDegree_map_eq_of_injective hin (parts 0 P)).trans
    ((parts_degree_exact 0 hn).trans ha)
  rw [parts_move_u,← hd,Polynomial.coeff_taylor_natDegree,Polynomial.leadingCoeff,
    Polynomial.coeff_map]
  rfl
def tip₂ (a y : ℕ) (P : Panel) : Panel := (parts 0 ((parts 1 P).coeff y)).coeff a
theorem tip₂_move (hn : P ≠ 0) (hy : degreeOf 1 P = y)
    (ha : degreeOf 0 ((parts 1 P).coeff y) = a) :
    tip₂ a y (R.move P) = R.move (tip₂ a y P) := by
  have hc : (parts 1 P).coeff y ≠ 0 := hy ▸ part_exists 1 hn
  unfold tip₂
  rw [parts_move_v,Polynomial.coeff_map]
  exact part_move_top R hc ha
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyHeight -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a : ℕ} {e : Exp} {R : Frame}
theorem tip₂_support (he : e ∈ (tip₂ a y P).support) :
    ∃ t ∈ P.support, t 0 = a ∧ t 1 = y ∧ e 0 = 0 ∧ e 1 = 0 ∧ e 2 = t 2 ∧ e 3 = t 3 := by
  obtain ⟨b,hb,hb',rfl⟩ := parts_support he
  obtain ⟨c,hc,hc',rfl⟩ := parts_support hb
  exact ⟨c,hc,by simpa using hb',hc',by simp⟩
theorem tip₂_fixed (a y : ℕ) (P : Panel) : jdeg (tip₂ a y P) = 0 := by
  apply Nat.eq_zero_of_le_zero;apply jdeg_le.mpr
  intro e he
  obtain ⟨_,_,_,_,h₀,h₁,_⟩ := tip₂_support he
  rw [h₀,h₁]
theorem tip₂_height (a y : ℕ) (P : Panel) :
    ht (tip₂ a y P) ≤ ht P-d₀*(a+y) := by
  apply ht_le.mpr
  intro e he
  obtain ⟨t,ht',h₀,h₁,hh₀,hh₁,hh₂,_⟩ := tip₂_support he
  have h := height_index ht'
  simp only [grade,h₀,h₁] at h
  simp only [grade,hh₀,hh₁,hh₂,add_zero,mul_zero,zero_add]
  omega
theorem tip₂_dvd (hn : P ≠ 0) (hy : degreeOf 1 P = y)
    (ha : degreeOf 0 ((parts 1 P).coeff y) = a) (hh : xVar^m ∣ R.shift P) :
    xVar^(cost a y m) ∣ R.shift (tip₂ a y P) := by
  rw [R.shift_scale] at hh ⊢
  rw [← tip₂_move R hn hy ha]
  have hd : xVar^(cost a y m) ∣ tip₂ a y (R.move P) := by
    apply divide_iff.mpr
    intro e he
    obtain ⟨t,ht',h₀,h₁,_,_,h₂,_⟩ := tip₂_support he
    rw [h₂]
    exact cost_le (R.move_jdeg P) ((R.move_slope P).trans hy.le) hh ht' h₀ h₁
  simpa only [map_pow,scale_x] using map_dvd scale hd
theorem total_cost (hg : GridData A f Γ) (hh : Exact A P q)
    (hn : P ≠ 0) (hy : degreeOf 1 P = y) (he : degreeOf 3 P ≤ E)
    (hs : 10*E+30 < Γ.card) :
    ∃ a : ℕ, a+y ≤ jdeg P ∧ ∑ i, cost a y (q i) ≤ ht P-d₀*(a+y) := by
  let a := degreeOf 0 ((parts 1 P).coeff y)
  have hc : (parts 1 P).coeff y ≠ 0 := hy ▸ part_exists 1 hn
  have hne := part_exists 0 hc
  change tip₂ a y P ≠ 0 at hne
  have hfix := tip₂_fixed a y P
  refine ⟨a,?_,?_⟩
  · obtain ⟨e,he'⟩ := support_nonempty.mpr hne
    obtain ⟨t,ht',h₀,h₁,_⟩ := tip₂_support he'
    simpa only [h₀,h₁] using jdeg_index ht'
  have he' : degreeOf 3 (tip₂ a y P) ≤ E :=
    (parts_other _ _ _ _).trans ((parts_other _ _ _ _).trans he)
  by_cases hv : Solves f Γ (tip₂ a y P)
  · have hi := hg.values (Subset.refl _) hne
      (Nat.eq_zero_of_le_zero ((degree1 _).trans hfix.le))
      ((degree0 _).trans (hfix.le.trans (show 0 ≤ 2 by decide))) he' (by decide) (by decide) hv
    omega
  unfold Solves at hv
  push Not at hv
  obtain ⟨z,hz,hv⟩ := hv
  refine le_trans ?_ (tip₂_height a y P)
  apply degree_floor hg.injective (hg.degree z hz) hv
  intro i
  exact (A i).contact_fixed (tip₂_dvd hn hy rfl (hh.vanish i)) hfix
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyResidual -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {e : Exp} {R : Frame} {n : ℕ}
theorem base_nonempty (A : Frame) (hi : Irreducible P) (hv : 0 < degreeOf 1 P) :
    ∃ d ∈ (A.move P).support, d 2 = 0 := by
  by_contra! hn
  have hh : xVar ^ 1 ∣ A.move P := divide_iff.mpr fun d hd => Nat.pos_of_ne_zero (hn d hd)
  rw [pow_one] at hh
  have hc := map_dvd A.reverse.move hh
  rw [A.move_back] at hc
  rcases hi.dvd_iff.mp hc with hu|hu
  · have hx := hu.map A.move
    have he : A.move (A.reverse.move xVar) = xVar := by
      simpa only [Frame.reverse_reverse] using A.reverse.move_back xVar
    rw [he] at hx
    exact (prime_X (i := (2 : Fin 4))).not_isUnit hx
  · have hz := (deg_dvd 1 hu.dvd (A.reverse.move_nonzero (X_ne_zero 2))).trans
      (A.reverse.move_slope xVar)
    rw [xVar] at hz
    simp [degreeOf_X] at hz
    omega
theorem order_bound (R : Frame) (hi : Irreducible P) (hu : jdeg P ≤ d)
    (hv : 0 < degreeOf 1 P) : ¬xVar^(d+degreeOf 1 P+1) ∣ R.shift P := by
  intro hh
  rw [R.shift_scale] at hh
  obtain ⟨e,he,hz⟩ := base_nonempty R hi hv
  have h := residue_order ((R.move_jdeg P).trans hu) (R.move_slope P) hh he hz
  omega
theorem exact_profile (A : I → Frame) (hi : Irreducible P) (hu : jdeg P ≤ d)
    (hv : 0 < degreeOf 1 P) : ∃ q, (∀ i, q i ≤ d + degreeOf 1 P) ∧ Exact A P q := by
  have hh (i : I) : ∃ n, ¬xVar^(n+1) ∣ (A i).shift P := ⟨d+degreeOf 1 P,order_bound (A i) hi hu hv⟩
  refine ⟨fun i => Nat.find (hh i),fun i => Nat.find_min' (hh i) (order_bound (A i) hi hu hv),?_,
    fun i => Nat.find_spec (hh i)⟩
  intro i
  cases he : Nat.find (hh i) with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n => exact not_not.mp (Nat.find_min (hh i) (show n < Nat.find (hh i) by omega))
theorem base_ne_zero (R : Frame) (hi : Irreducible P) (hv : 0 < degreeOf 1 P) :
    (parts 2 (R.move P)).coeff 0 ≠ 0 := by
  obtain ⟨e,he,hz⟩ := base_nonempty R hi hv
  intro h
  apply mem_support_iff.mp he
  rw [← parts_at_exp 2 he,hz,h]
  rfl
theorem residue_shape (h : m+2 > d+y) (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (hh : xVar^m ∣ scale P) (he : e ∈ ((parts 2 P).coeff 0).support) :
    m-y ≤ e 0 ∧ e 0 ≤ d ∧ e 1 = 0 := by
  obtain ⟨t,ht,hx,rfl⟩ := parts_support he
  have hq := residue_order hu hv hh ht hx
  have hu' := (jdeg_index ht).trans hu
  simp
  omega
theorem divide_u (h : ∀ e ∈ P.support, n ≤ e 0) : uVar^n ∣ P := by
  rw [P.as_sum]
  refine Finset.dvd_sum fun d hd => ?_
  rw [monomial4]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (h d hd)) _) _) _) _
theorem x_dvd_rest (P : Panel) : xVar ∣ P - (parts 2 P).coeff 0 := by
  have hh : Polynomial.X ∣ parts 2 P - Polynomial.C ((parts 2 P).coeff 0) := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero,sub_self]
  have hd := map_dvd (Polynomial.evalRingHom xVar) hh
  rw [map_sub,Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C] at hd
  rw [xVar,parts_at] at hd
  exact hd
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyChip -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
theorem at_zero (R : Frame) (F : Polynomial L) (z : L) :
    Polynomial.X ∣ delta R F z ↔ R.hit F z := by
  rw [Polynomial.X_dvd_iff,delta,Polynomial.coeff_sub,Polynomial.taylor_coeff_zero,
    Polynomial.coeff_C_zero,sub_eq_zero,Frame.hit]
theorem at_miss (hs : sample F z P = 0) (hm : ¬ R.hit F z)
    (he : (parts 2 (R.move P)).coeff 0 = uVar^n*Q) :
    Polynomial.X ∣ sample (delta R F z) z Q := by
  have h := map_dvd (sample (delta R F z) z) (x_dvd_rest (R.move P))
  rw [map_sub,moved,hs,map_zero,zero_sub,he,map_mul,map_pow] at h
  rw [show sample (delta R F z) z xVar = Polynomial.X from insert_X ..,
    show sample (delta R F z) z uVar = delta R F z from insert_U ..] at h
  rw [dvd_neg] at h
  rcases Polynomial.prime_X.dvd_or_dvd h with hc|hc
  · exact (hm ((at_zero ..).mp (Polynomial.prime_X.dvd_of_dvd_pow hc))).elim
  exact hc
structure Chip (F : K → Polynomial L) (Γ : Finset K) (R : Frame) (E r : ℕ) where
  W : Panel
  nonzero : W ≠ 0
  valCap : degreeOf 0 W ≤ 2-r
  freeV : degreeOf 1 W = 0
  freeX : degreeOf 2 W = 0
  seed : degreeOf 3 W ≤ E
  miss : ∀ z ∈ Γ, 0 < r → ¬ R.hit (F z) (label z) →
    Polynomial.X ∣ sample (delta R (F z) (label z)) (label z) W
def rho (d y m : ℕ) := m+2-(d+y)
theorem make_chip (hi : Irreducible P) (hu : jdeg P ≤ d)
    (hv : degreeOf 1 P = y) (hy : 0 < y) (he : degreeOf 3 P+d ≤ E)
    (hz : Solves f Γ P) (hh : xVar^m ∣ R.shift P) :
    Nonempty (Chip f Γ R E (rho d y m)) := by
  by_cases ha : m+2 ≤ d+y
  · refine ⟨1,one_ne_zero,?_,?_,?_,?_,?_⟩
    · simp
    · simp
    · simp
    · simp
    intro z hz hs
    unfold rho at hs
    omega
  rw [R.shift_scale] at hh
  let U := (parts 2 (R.move P)).coeff 0
  have hs (e : Exp) (he : e ∈ U.support) : m-y ≤ e 0 ∧ e 0 ≤ d ∧ e 1 = 0 :=
    residue_shape (by omega) ((R.move_jdeg P).trans hu) ((R.move_slope P).trans hv.le) hh he
  obtain ⟨Q,hQ⟩ := divide_u (P := U) (n := m-y) (fun e he => (hs e he).1)
  have hn : U ≠ 0 := base_ne_zero R hi (by omega)
  have hq : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hn : uVar^(m-y)*Q ≠ 0)
  have hbound (i : Fin 4) := deg_dvd i (show Q ∣ U from hQ ▸ dvd_mul_left _ _) hn
  refine ⟨Q,hq,?_,?_,?_,?_,?_⟩
  · have hud : degreeOf 0 U ≤ d := degreeOf_le_iff.mpr fun e he => (hs e he).2.1
    rw [hQ,degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hq,degreeOf_X_self_pow] at hud
    unfold rho
    omega
  · apply Nat.eq_zero_of_le_zero
    exact (hbound _).trans (degreeOf_le_iff.mpr fun e he => (hs e he).2.2.le)
  · exact Nat.eq_zero_of_le_zero ((hbound _).trans (parts_clean 2 _ _).le)
  · exact (hbound _).trans ((parts_other _ _ _ _).trans ((R.move_seed P).trans (by omega)))
  intro z hz' _ hm
  exact at_miss (hz z hz') hm hQ
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyTile -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
abbrev tile (u S : ℕ) := Congruence.plane u 1 S 1
theorem tile_rank (u S : ℕ) : finrank L (tile u S) = S*u := by
  rw [Congruence.plane_rank,one_mul,mul_one]
theorem tile_row (R : Frame) (k : ℕ) (hp : P ∈ box B 0 S h) :
    (parts 2 (R.move P)).coeff k ∈ tile (B+1) (S+B) := by
  apply Congruence.shelf_mem.mpr
  intro e he
  obtain ⟨t,ht,_,rfl⟩ := parts_support he
  obtain ⟨hu,hv,hz⟩ := mem_strip.mp (R.move_strip (box_strip hp)) t ht
  simp
  omega
theorem tile_cap (hp : P ∈ tile u S) (hn : P ≠ 0) :
    degreeOf 0 P < u ∧ degreeOf 1 P = 0 ∧ degreeOf 2 P = 0 ∧ degreeOf 3 P < S := by
  obtain ⟨e,he⟩ := support_nonempty.mpr hn
  have hs := Congruence.shelf_mem.mp hp
  obtain ⟨hu,_,_,hz⟩ := hs e he
  refine ⟨(degreeOf_lt_iff (Nat.zero_lt_of_lt hu)).mpr (fun e he => (hs e he).1),
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_),
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_),
    (degreeOf_lt_iff (Nat.zero_lt_of_lt hz)).mpr (fun e he => (hs e he).2.2.2)⟩
  · exact fun e he => Nat.le_of_lt_succ (hs e he).2.1
  exact fun e he => Nat.le_of_lt_succ (hs e he).2.2.1
theorem tile_mem (hu : degreeOf 0 P < u) (hv : degreeOf 1 P ≤ 0)
    (hx : degreeOf 2 P ≤ 0) (hz : degreeOf 3 P < S) : P ∈ tile u S := by
  apply Congruence.shelf_mem.mpr
  intro e he
  exact ⟨(monomial_le_degreeOf 0 he).trans_lt hu,
    Nat.lt_succ_of_le ((monomial_le_degreeOf 1 he).trans hv),
    Nat.lt_succ_of_le ((monomial_le_degreeOf 2 he).trans hx),
    (monomial_le_degreeOf 3 he).trans_lt hz⟩
def Chip.piece (C : Chip f Γ R E r) (l k : ℕ) := uVar^l * C.W^k
theorem Chip.piece_ne (C : Chip f Γ R E r) (l k : ℕ) : C.piece l k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ C.nonzero)
abbrev room (r E B S l k : ℕ) := tile (B+1-(l+k*(2-r))) (S-k*E)
theorem room_fit (C : Chip f Γ R E r) (hp : P ∈ room r E B S l k) :
    C.piece l k * P ∈ tile (B+1) (S+B) := by
  by_cases hn : P = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨hu,hv,hx,hz⟩ := tile_cap hp hn
  have ht (i : Fin 4) : degreeOf i (C.piece l k * P) ≤
      l*degreeOf i uVar+k*degreeOf i C.W+degreeOf i P :=
    (degreeOf_mul_le ..).trans (Nat.add_le_add_right
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..))) _)
  apply tile_mem
  · refine (ht 0).trans_lt ?_
    rw [uVar,degreeOf_X_self,mul_one]
    have := Nat.mul_le_mul_left k C.valCap
    omega
  · refine (ht 1).trans ?_
    simp [C.freeV,hv,uVar,degreeOf_X]
  · refine (ht 2).trans ?_
    simp [C.freeX,hx,uVar,degreeOf_X]
  · refine (ht 3).trans_lt ?_
    simp [uVar,degreeOf_X]
    have := Nat.mul_le_mul_left k C.seed
    omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyPort -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
def row (R : Frame) (j : ℕ) : Panel →ₗ[L] Panel where
  toFun P := (parts 2 (R.move P)).coeff j
  map_add' P Q := by rw [map_add,map_add,Polynomial.coeff_add]
  map_smul' a P := by rw [map_smul,map_smul,AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply]
def rowMap (R : Frame) (B S h j : ℕ) :
    box B 0 S h →ₗ[L] tile (B+1) (S+B) :=
  ((row R j).comp (box B 0 S h).subtype).codRestrict _ (fun Q => tile_row R j Q.property)
namespace Chip
variable (C : Chip f Γ R E r)
def multiples (B S l k : ℕ) :
    room r E B S l k →ₗ[L] tile (B+1) (S+B) :=
  ((LinearMap.mulLeft L (C.piece l k)).comp (room r E B S l k).subtype).codRestrict _
    (fun P => room_fit C P.property)
theorem multiples_inj (B S l k : ℕ) : Function.Injective (C.multiples B S l k) := by
  intro x y he
  exact Subtype.ext (mul_left_cancel₀ (C.piece_ne l k) (congrArg Subtype.val he))
abbrev Port (B S l k : ℕ) := tile (B+1) (S+B) ⧸ LinearMap.range (C.multiples B S l k)
def test (B S l k h j : ℕ) : box B 0 S h →ₗ[L] C.Port B S l k :=
  (LinearMap.range (C.multiples B S l k)).mkQ.comp (rowMap R B S h j)
theorem test_zero {j : ℕ} {x : box B 0 S h} (hx : C.test B S l k h j x = 0) :
    C.piece l k ∣ (parts 2 (R.move x.val)).coeff j := by
  change (LinearMap.range (C.multiples B S l k)).mkQ (rowMap R B S h j x) = 0 at hx
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨y,hy⟩ := hx
  exact ⟨y.val,congrArg Subtype.val hy.symm⟩
def fee (r E B S l k : ℕ) := (S+B)*(B+1) - (S-k*E)*(B+1-(l+k*(2-r)))
theorem port_rank (B S l k : ℕ) :
    finrank L (C.Port B S l k) = fee r E B S l k := by
  have hc := Submodule.finrank_quotient_add_finrank (LinearMap.range (C.multiples B S l k))
  rw [LinearMap.finrank_range_of_inj (C.multiples_inj B S l k),tile_rank (B+1) (S+B),
    tile_rank (B+1-(l+k*(2-r))) (S-k*E)] at hc
  unfold fee
  rw [← hc,Nat.add_sub_cancel]
abbrev Site (B S m v : ℕ) := ∀ j : Fin (m+v*r), C.Port B S (m+v*r-j.val) (v*r-j.val)
def siteMap (B S m v h : ℕ) : box B 0 S h →ₗ[L] C.Site B S m v :=
  LinearMap.pi fun j => C.test B S (m+v*r-j.val) (v*r-j.val) h j.val
def siteFee (r E B S m v : ℕ) :=
  ∑ j ∈ range (m+v*r), fee r E B S (m+v*r-j) (v*r-j)
theorem site_rank (B S m v : ℕ) :
    finrank L (C.Site B S m v) = siteFee r E B S m v := by
  unfold Site siteFee
  let _ : ∀ j : Fin (m+v*r), Module.Free L (C.Port B S (m+v*r-j.val) (v*r-j.val)) :=
    fun _ => inferInstance
  rw [finrank_pi_fintype,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun j _ => C.port_rank ..)
end Chip
end Tiny
end Pressure
end Quartz72
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyContact -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
theorem slot_order (P : Panel) (F : Polynomial L) (z : L) (n : ℕ)
    (hh : ∀ j < n, Polynomial.X^(n-j) ∣ sample F z ((parts 2 P).coeff j)) :
    Polynomial.X^n ∣ sample F z P := by
  conv_rhs => rw [← parts_at 2 P,Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _),map_sum]
  refine Finset.dvd_sum fun j _ => ?_
  rw [map_mul,map_pow]
  have hX : sample F z (MvPolynomial.X 2) = Polynomial.X := insert_X ..
  rw [hX]
  by_cases hj : j < n
  · have hd := mul_dvd_mul (hh j hj) (dvd_refl (Polynomial.X^j))
    rw [← pow_add,Nat.sub_add_cancel hj.le] at hd
    exact hd
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
theorem Chip.order (C : Chip f Γ R E r) {x : box B 0 S h} (y : K) (hy : y ∈ Γ)
    (hx : C.siteMap B S m v h x = 0) :
    (Polynomial.X - Polynomial.C R.α)^((if R.hit (f y) (label y) then m else 0)+v*r) ∣
      sample (f y) (label y) x.val := by
  apply Sheet.remove_taylor
  rw [← moved]
  apply slot_order
  intro j hj
  have hj' : j < m+v*r := by split at hj <;> omega
  have hd := C.test_zero (l := m+v*r-j) (k := v*r-j) (x := x) (j := j)
    (congrFun hx ⟨j,hj'⟩)
  have hs := map_dvd (sample (delta R (f y) (label y)) (label y)) hd
  rw [piece,map_mul,map_pow,map_pow,show sample (delta R (f y) (label y)) (label y)
    uVar = delta R (f y) (label y) from insert_U ..] at hs
  split
  next hh =>
    exact dvd_trans (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ((at_zero ..).mpr hh) _) _) hs
  next hh =>
    rw [zero_add]
    have hr : 0 < r := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn,hh] at hj
    exact dvd_trans (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (C.miss y hy hr hh) _) _) hs
variable {D : I → ℕ}
abbrev SiteTable (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v : ℕ) :=
  ∀ i, (T i).Site B S m v
def report (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v h : ℕ) :
    box B 0 S h →ₗ[L] SiteTable T B S m v :=
  LinearMap.pi fun i => (T i).siteMap B S m v h
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 180000
instance Chip.site_free (C : Chip f Γ R E r) (B S m v : ℕ) : Module.Free L (C.Site B S m v) := by
  let _ : ∀ j : Fin (m+v*r), Module.Free L (C.Port B S (m+v*r-j.val) (v*r-j.val)) :=
    fun _ => inferInstance
  unfold Site
  infer_instance
instance Chip.site_finite (C : Chip f Γ R E r) (B S m v : ℕ) : Module.Finite L (C.Site B S m v) := by
  let _ : ∀ j : Fin (m+v*r), Module.Finite L (C.Port B S (m+v*r-j.val) (v*r-j.val)) :=
    fun _ => inferInstance
  unfold Site
  infer_instance
theorem table_rank (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v : ℕ) :
    finrank L (SiteTable T B S m v) = ∑ i, Chip.siteFee (D i) E B S m v := by
  let _ : ∀ i : I, Module.Free L ((T i).Site B S m v) := fun _ => inferInstance
  rw [finrank_pi_fintype]
  exact sum_congr rfl (fun i _ => (T i).site_rank ..)
theorem table_solves (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    {x : box B 0 S h} (hn : x.val ≠ 0) (hx : report T B S m v h x = 0)
    (hh : h ≤ m*target + v*∑ i, D i) : Solves f Γ x.val := by
  intro y hy
  by_contra hs
  have hz i := (T i).order (m:=m) (v:=v) y hy (x:=x) (congrFun hx i)
  have hd := degree_floor hg.injective (hg.degree y hy) hs _ hz
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm,← mul_sum] at hd
  exact (box_caps x.property hn).2.2.2.not_ge
    ((hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left m (hg.hits y hy)) _)).trans hd)
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyPrice -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
variable {s a b c : ℕ} {D : I → ℕ}
/- Measure the interpolation width in units of ceil(E/2). The bound
E ≤ 2*W allows the same site calculation at a half-integral multiple
of the seed degree. The rounding cost is charged in residual_price. -/
def pureFee (r s B l k : ℕ) :=
  s*(B+1) - (s-2*k)*(B+1-(l+k*(2-r)))
def pureSite (r s B m v : ℕ) :=
  ∑ j ∈ range (m+v*r), pureFee r s B (m+v*r-j) (v*r-j)
theorem fee_scale (r s B l k E W : ℕ) (hw : E ≤ 2*W) :
    Chip.fee r E B (s*W) l k ≤ pureFee r s B l k*W+B*(B+1) := by
  have h : k*E ≤ 2*k*W := by
    rw [mul_comm 2 k,mul_assoc]
    exact Nat.mul_le_mul_left _ hw
  have hh := Nat.mul_le_mul_right (B+1-(l+k*(2-r))) (Nat.sub_le_sub_left h (s*W))
  rw [← Nat.sub_mul] at hh
  unfold Chip.fee pureFee
  rw [add_mul,Nat.sub_mul (s*(B+1)),mul_right_comm s W]
  rw [mul_right_comm (s-2*k) W] at hh
  omega
theorem site_scale (hr : r ≤ 2) (hs : pureSite r s B m v ≤ a+b*r) (E W : ℕ) (hw : E ≤ 2*W) :
    Chip.siteFee r E B (s*W) m v ≤ (a+b*r)*W+(m+2*v)*(B*(B+1)) := by
  unfold Chip.siteFee
  refine (sum_le_sum (s:=range (m+v*r)) (fun j _ => fee_scale r s B (m+v*r-j) (v*r-j) E W hw)).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,card_range]
  have := Nat.mul_le_mul_left v hr
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_right _ (by omega))
theorem site_total (hD : ∀ i, D i ≤ 2)
    (hs : ∀ r ≤ 2, pureSite r s B m v ≤ a+b*r) (E W : ℕ) (hw : E ≤ 2*W) :
    ∑ i, Chip.siteFee (D i) E B (s*W) m v ≤
      (sites*a+b*∑ i,D i)*W + sites*((m+2*v)*(B*(B+1))) := by
  refine (sum_le_sum (s:=univ) (fun i _ => site_scale (hD i) (hs _ (hD i)) E W hw)).trans ?_
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,sum_const_push hi,sum_const_push hi,← mul_sum]
theorem residual_room (hf : 1000000 ≤ E)
    (ht : (sites*a+b*c) + 1 ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (he : sites*((m+2*v)*(B*(B+1))) < 1000000*n)
    (hh : (sites*a+b*c)+n ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (hz : b ≤ s*cols B 0*v)
    (hd : c ≤ l) :
    (sites*a+b*l)*E+sites*((m+2*v)*(B*(B+1))) <
      s*E*layers B 0 (m*target+v*l) := by
  have h₀ : sites*((m+2*v)*(B*(B+1))) < n*E :=
    he.trans_le (by rw [mul_comm n]; exact Nat.mul_le_mul_right _ hf)
  have h₁ : d₀*weights B 0 ≤ cols B 0*(m*target+v*c) := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he.le,mul_zero] at ht
    omega
  rw [Nat.mul_sub,Nat.le_sub_iff_add_le (Nat.mul_le_mul_left _ h₁)] at hh
  have h₂ := Nat.mul_le_mul_right (l-c) hz
  have h₃ := Nat.mul_le_mul_left s (Miss.layer_floor B 0 (m*target+v*l))
  rw [Nat.mul_sub,Nat.mul_sub] at h₂
  have h₄ : sites*a+b*l+n ≤ s*layers B 0 (m*target+v*l) := by
    rw [mul_add (cols B 0),mul_add s] at hh h₃
    rw [← mul_assoc (cols B 0) v,← mul_assoc s _ c,← mul_assoc s _ v] at hh
    rw [mul_add s,← mul_assoc (cols B 0) v,← mul_assoc s _ l,← mul_assoc s _ v] at h₃
    have hd' := Nat.mul_le_mul_left (s*cols B 0*v) hd
    omega
  rw [mul_right_comm s E]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ h₄)
  rw [add_mul _ n]
  exact Nat.add_lt_add_left h₀ _
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyReg -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
variable {s a b c : ℕ} {D : I → ℕ}
instance table_finite (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v : ℕ) :
    Module.Finite L (SiteTable T B S m v) := by
  unfold SiteTable
  infer_instance
theorem choices {M : Type} [AddCommMonoid M] [Module L M] [Module.Finite L M]
    (F : box B 0 S h →ₗ[L] M) (hc : finrank L M < finrank L (box B 0 S h)) :
    ∃ x : box B 0 S h, x.val ≠ 0 ∧ F x = 0 := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup L
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := F) hc)
  exact ⟨x,fun he => hn (Subtype.ext he),hx⟩
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 300000
theorem table_choose (T : ∀ i, Chip f Γ (A i) E (D i))
    (hc : (∑ i, Chip.siteFee (D i) E B S m v) < S*layers B 0 h) :
    ∃ x : box B 0 S h, x.val ≠ 0 ∧ report T B S m v h x = 0 := by
  exact @choices B S h (SiteTable T B S m v) inferInstance _
    (table_finite T B S m v) (report T B S m v h)
    ((table_rank T B S m v).trans_lt (hc.trans_eq (box_rank B 0 S h).symm))
theorem residual_test (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hB : 2 ≤ B) (hd : B ≤ 448)
    (hh : h ≤ m*target+v*∑ i, D i)
    (hc : (∑ i, Chip.siteFee (D i) E B S m v) < S*layers B 0 h) :
    10000*Γ.card ≤ 10000*B + 10000*(S+B) + 89000*(B-1)*(S+B) := by
  obtain ⟨x,hne,hx⟩ := table_choose T hc
  obtain ⟨hu,hv,he,_⟩ := box_caps x.property hne
  exact hg.values (Subset.refl _) hne (Nat.eq_zero_of_le_zero hv) ((degree0 _).trans hu)
    he.le hB hd (table_solves (x := x) (m := m) (v := v) T hg hne hx hh)
theorem residual_price (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 2000000 ≤ E) (hB : 2 ≤ B) (hd : B ≤ 448)
    (hs : ∀ r ≤ 2, pureSite r s B m v ≤ a+b*r)
    (ht : (sites*a+b*c) + 1 ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (he : sites*((m+2*v)*(B*(B+1))) < 1000000*n)
    (hh : (sites*a+b*c)+n ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (hz : b ≤ s*cols B 0*v)
    (hc : c ≤ ∑ i, D i) :
    10000*Γ.card ≤ 10000*B + 10000*(s*((E+1)/2)+B) + 89000*(B-1)*(s*((E+1)/2)+B) :=
  residual_test T hg hB hd le_rfl ((site_total hD hs E ((E+1)/2) (by omega)).trans_lt
    (residual_room (by omega : 1000000 ≤ (E+1)/2) ht he hh hz hc))
theorem pure_31 (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 2000000 ≤ E) (hc : 174581 ≤ ∑ i, D i) :
    Γ.card ≤ 14356*E := by
  have hs : ∀ r ≤ 2, pureSite r 107 31 17 7 ≤ 16371+19005*r := by
    intro r hr
    interval_cases r <;> decide +kernel
  have ht := residual_price (n := 8062) T hg hD hf (by decide) (by decide) hs
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) hc
  omega
theorem pure_109 (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 2000000 ≤ E) (hc : 150200 ≤ ∑ i, D i) :
    Γ.card ≤ 398470*E := by
  have hs : ∀ r ≤ 2, pureSite r 828 109 61 24 ≤ 1565748+1718792*r := by
    intro r hr
    interval_cases r <;> decide +kernel
  have ht := residual_price (n := 342599) T hg hD hf (by decide) (by decide) hs
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) hc
  omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyLine -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
theorem trunc_line (h : ℕ) (hh : (a+b)*x = a*lo + b*hi) :
    (a+b)*(h-x) ≤ a*(h-lo)+b*(h-hi) := by
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,hh,add_mul]
  omega
theorem layers_line (B w h k : ℕ) (hh : (a+b)*x = a*lo + b*hi) :
    (a+b)*layers B w (h-(k+x)) ≤ a*layers B w (h-(k+lo)) + b*layers B w (h-(k+hi)) := by
  unfold layers
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (a+b),mul_left_comm a,mul_left_comm b,← mul_add,
    show h-(k+x)-d₀*i = h-k-d₀*i-x by omega,
    show h-(k+lo)-d₀*i = h-k-d₀*i-lo by omega,
    show h-(k+hi)-d₀*i = h-k-d₀*i-hi by omega]
  exact Nat.mul_le_mul_left _ (trunc_line _ hh)
theorem line_lift (B w h k : ℕ) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h₀ : a*lo + b*layers B w (h-(k+lo)) + c ≤ z)
    (h₁ : a*hi + b*layers B w (h-(k+hi)) + c ≤ z) :
    a*x + b*layers B w (h-(k+x)) + c ≤ z := by
  by_cases he : lo = hi
  · rwa [show x = lo by omega]
  let u := hi-x
  let v := x-lo
  have hv : 0 < u+v := by unfold u v;omega
  have hm : (u+v)*x = u*lo+v*hi := by
    conv_rhs => rw [show hi = x+u by unfold u;omega, mul_add v,← add_assoc,
      mul_comm v u, add_right_comm (u*lo),← mul_add, show lo+v = x by unfold v;omega]
    rw [add_mul]
  have hf := layers_line B w h k hm
  obtain hh := Nat.add_le_add (Nat.mul_le_mul_left u h₀) (Nat.mul_le_mul_left v h₁)
  apply Nat.le_of_mul_le_mul_left _ hv
  refine le_trans ?_ ((add_mul u v z).symm ▸ hh : _ ≤ (u+v)*z)
  rw [mul_add (u+v),mul_add (u+v),mul_left_comm (u+v) a,hm,mul_left_comm (u+v) b]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left b hf) _) _) ?_
  exact le_of_eq (by ring)
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyBlend -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
theorem mix_width (he : e ≤ E) (hs : 1 ≤ k) (hE : 2000000 ≤ E)
    (hl : (k-1)*a+k*b+c ≤ k*d+(k-1)*y)
    (hh : k*a+k*b+c ≤ k*d+k*y)
    (hc : B*(b+y) < c*2000000) :
    (k*E-e)*a+(k*E+B)*b < k*E*d+(k*E-e-B)*y := by
  have hm := Nat.add_le_add (Nat.mul_le_mul_left e hl) (Nat.mul_le_mul_left (E-e) hh)
  have hm' : (k*E-e)*a+k*E*b+c*E ≤ k*E*d+(k*E-e)*y := by
    have ha : e*(k-1)+(E-e)*k=k*E-e := by
      rw [Nat.mul_sub,Nat.sub_mul,mul_one,mul_comm E k]
      have h₁ := Nat.mul_le_mul_left e hs
      rw [mul_one] at h₁
      have h₂ := Nat.mul_le_mul_right k he
      rw [mul_comm E k] at h₂
      omega
    have hf : e*k+(E-e)*k=k*E := by rw [← add_mul,Nat.add_sub_of_le he,mul_comm]
    conv_lhs => rw [← ha, ← hf, show c*E = e*c+(E-e)*c by rw [← add_mul,Nat.add_sub_of_le he,mul_comm]]
    conv_rhs => rw [← ha, ← hf]
    convert hm using 1 <;> ring
  have h₀ := hc.trans_le (Nat.mul_le_mul_left c hE)
  rw [mul_add] at h₀
  rw [add_mul,Nat.sub_mul (k*E-e) B]
  omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyRay -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
def extra (d y a : ℕ) := (d-y-a)*d₀
def limit (d y a : ℕ) := (d-a)*sites - extra d y a
structure Fare where
  base : ℕ
  cost : ℕ
  rho : ℕ
structure Rule where
  d : ℕ
  y : ℕ
  a : ℕ
  cap : ℕ
  B : ℕ
  w : ℕ
  m : ℕ
  s : ℕ
  lo : ℕ
  hi : ℕ
  lower : Fare
  upper : Fare
namespace Rule
variable (R : Rule)
def h := R.m*target
def n := R.y*R.B+(R.d-R.y)*R.w
def columns := layers R.B R.w R.h
def left (x : ℕ) := layers (R.B-R.d) (R.w-R.y) (R.h-(R.d*d₀+x))
def full := sites*area R.B R.w R.m
def sub := sites*area (R.B-R.d) (R.w-R.y) R.m
def margin := R.B*(R.full+R.sub)/2000000+1
def slot (T : Fare) (u j : ℕ) : Prop :=
  1000*(R.s*area R.B R.w R.m) ≤
    T.base+T.cost*cost R.a R.y j+T.rho*rho R.d R.y j+
    1000*(u*area (R.B-R.d) (R.w-R.y) (R.m-j))
def edge (T : Fare) (u x : ℕ) : Prop :=
  T.cost*x + (1000*u)*R.left x +
    (sites*T.base + T.cost*extra R.d R.y R.a + T.rho*R.cap + 1000*R.margin) ≤
      1000*(R.s*R.columns)
def good (T : Fare) (u : ℕ) : Prop :=
  (∀ j ≤ R.d+R.y, R.slot T u j) ∧ R.edge T u R.lo ∧ R.edge T u R.hi
def regular (z : ℕ) : Prop :=
  R.d ≤ R.B ∧ R.y ≤ R.w ∧ 1 ≤ R.s ∧ 2 ≤ R.n ∧ R.n ≤ 448 ∧
  10000*R.n + 10000*R.n + 89000*(R.n-1)*R.n ≤ 10000*2000000 ∧
  10000*(R.y*R.s+R.w) + 89000*(R.n-1)*(R.y*R.s+R.w) + 10000 ≤ 10000*z
structure Checked (z : ℕ) : Prop where
  valid : R.regular z
  low : R.good R.lower (R.s-1)
  high : R.good R.upper R.s
variable {R} {T : Fare}
theorem good.interior (hc : R.good T u)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) : R.edge T u x :=
  line_lift (R.B-R.d) (R.w-R.y) R.h (R.d*d₀) hlo hhi hc.2.1 hc.2.2
theorem good.upper_bound (hc : R.good T u)
    (hq : ∀ i, q i ≤ R.d+R.y)
    (hr : ∑ i, rho R.d R.y (q i) ≤ R.cap)
    (hk : ∑ i, cost R.a R.y (q i) ≤ x+extra R.d R.y R.a)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) :
    u*R.left x+R.s*R.full+R.margin ≤ R.s*R.columns+u*savings q R.d R.y R.B R.w R.m := by
  have hs := sum_le_sum (s:=univ) (fun i _ => hc.1 _ (hq i))
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [sum_const_push hi,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const_push hi,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hs
  have he := hc.interior hlo hhi
  unfold edge at he
  have hk' := Nat.mul_le_mul_left T.cost hk
  rw [mul_add] at hk'
  have hr' := Nat.mul_le_mul_left T.rho hr
  rw [mul_left_comm sites 1000,mul_left_comm sites R.s] at hs
  rw [mul_assoc 1000 u] at he
  unfold full savings
  omega
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyRing -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
theorem savings_sub (q : I → ℕ) (R : Rule) :
    savings q R.d R.y R.B R.w R.m ≤ R.sub := by
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [savings,sub,← sum_const_push hi]
  exact sum_le_sum fun i _ => Plan.area_mono (Nat.sub_le _ _)
theorem below_margin (R : Rule) (q : I → ℕ) :
    R.B*(R.full+savings q R.d R.y R.B R.w R.m) < R.margin*2000000 := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left R.B (Nat.add_le_add_left (savings_sub q R) _)) ?_
  unfold margin
  omega
theorem Checked.pays (hc : R.Checked z)
    (hq : ∀ i, q i ≤ R.d+R.y)
    (hr : ∑ i, rho R.d R.y (q i) ≤ R.cap)
    (hk : ∑ i, cost R.a R.y (q i) ≤ x+extra R.d R.y R.a)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) (hx : R.d*d₀+x ≤ ht P)
    (he : degreeOf 3 P ≤ E) (hE : 2000000 ≤ E) :
    budget P q R.d R.y R.B R.w R.m (R.s*E) := by
  have hh := mix_width he hc.valid.2.2.1 hE (hc.low.upper_bound hq hr hk hlo hhi)
    (hc.high.upper_bound hq hr hk hlo hhi) (R.below_margin q)
  exact lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (layers_mono (Nat.sub_le_sub_left hx R.h))) _) hh
theorem regular.price (hr : R.regular z) (hE : 2000000 ≤ E)
    (hc : let t := R.y*(R.s*E)+R.w*E+R.n
          10000*k ≤ 10000*R.n+10000*t+89000*(R.n-1)*t) :
    k ≤ z*E := by
  obtain ⟨_,_,_,_,_,ha,hb⟩ := hr
  have hh := Nat.mul_le_mul_right E hb
  have he := ha.trans (Nat.mul_le_mul_left 10000 hE)
  rw [add_mul,add_mul,mul_assoc 10000,mul_assoc _ (R.y*R.s+R.w),
    mul_assoc 10000 z,add_mul,mul_assoc R.y] at hh
  dsimp only at hc
  rw [mul_add 10000 _ R.n,mul_add _ _ R.n] at hc
  omega
theorem Checked.apply (hc : R.Checked z) (hg : GridData A f Γ)
    (hi : Irreducible P) (hu : jdeg P = R.d) (hv : degreeOf 1 P = R.y)
    (hy : 0 < R.y) (hh : Exact A P q) (hz : Solves f Γ P)
    (hq : ∀ i, q i ≤ R.d+R.y)
    (hr : ∑ i, rho R.d R.y (q i) ≤ R.cap)
    (hk : ∑ i, cost R.a R.y (q i) ≤ x+extra R.d R.y R.a)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) (hx : R.d*d₀+x ≤ ht P)
    (he : degreeOf 3 P ≤ E) (hE : 2000000 ≤ E) :
    Γ.card ≤ z*E := by
  have h := hc.valid
  exact h.price hE (reach hg hi hu hv hy hh hz he h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1
    (hc.pays hq hr hk hlo hhi hx he hE))
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyCheck -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
open Deck.Adjust.Round
def slotTest (R : Rule) (T : Fare) (u j : ℕ) : Bool :=
  decide (1000*(R.s*rows R.w R.m (R.B+1)) ≤
    T.base+T.cost*cost R.a R.y j+T.rho*rho R.d R.y j+
    1000*(u*rows (R.w-R.y) (R.m-j) (R.B-R.d+1)))
def edgeTest (R : Rule) (T : Fare) (u x : ℕ) : Bool :=
  let b := rows R.w R.m (R.B+1)
  let w := rows (R.w-R.y) R.m (R.B-R.d+1)
  let k := R.B*(sites*b+sites*w)/2000000+1
  decide (T.cost*x + (1000*u)*R.left x +
    (sites*T.base + T.cost*extra R.d R.y R.a + T.rho*R.cap + 1000*k) ≤
      1000*(R.s*R.columns))
def test (R : Rule) (T : Fare) (u : ℕ) : Bool :=
  (List.range (R.d+R.y+1)).all (R.slotTest T u) && R.edgeTest T u R.lo && R.edgeTest T u R.hi
theorem edge_test {T : Fare} (hc : R.edgeTest T u x) : R.edge T u x := by
  rw [edgeTest] at hc
  simpa only [edge,margin,full,sub,quick] using of_decide_eq_true hc
theorem by_test {T : Fare} (hc : R.test T u) : R.good T u := by
  simp only [test,Bool.and_eq_true,List.all_eq_true] at hc
  refine ⟨?_,edge_test hc.1.2,edge_test hc.2⟩
  intro j hj
  have hh := hc.1.1 j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [slotTest] at hh
  simpa only [slot,quick] using of_decide_eq_true hh
theorem by_tests (hv : R.regular z)
    (h₁ : R.test R.lower (R.s-1)) (h₂ : R.test R.upper R.s) : R.Checked z :=
  ⟨hv,by_test h₁,by_test h₂⟩
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyDuo -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c220 : Rule := ⟨2,2,0,174581,29,7,22,10,0,524288,⟨5052184,1292816,271592⟩,⟨3893538,1436462,301769⟩⟩
theorem c220_ok : c220.Checked 14356 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c320 : Rule := ⟨3,2,0,174581,33,7,25,7,0,655361,⟨5129312,954688,485312⟩,⟨3604197,1113803,566197⟩⟩
theorem c320_ok : c320.Checked 14356 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c321a : Rule := ⟨3,2,1,174581,32,7,24,8,0,350000,⟨5550000,1512000,0⟩,⟨4208000,1728000,0⟩⟩
theorem c321a_ok : c321a.Checked 14356 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c321b : Rule := ⟨3,2,1,174581,32,7,24,8,350001,524288,⟨7020000,42000,735000⟩,⟨5936000,0,888000⟩⟩
theorem c321b_ok : c321b.Checked 14356 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyTri -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c330 : Rule := ⟨3,3,0,150200,47,14,36,38,0,786432,⟨65834126,16795937,3146032⟩,⟨60196238,17249881,3231060⟩⟩
theorem c330_ok : c330.Checked 398470 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c430 : Rule := ⟨4,3,0,150200,47,12,36,35,0,917505,⟨61850398,12699801,5660199⟩,⟨56978352,13073324,5826676⟩⟩
theorem c430_ok : c430.Checked 398470 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c431 : Rule := ⟨4,3,1,150200,47,12,35,35,0,786432,⟨67049238,12455381,2272310⟩,⟨62731568,12821716,2339142⟩⟩
theorem c431_ok : c431.Checked 398470 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c440 : Rule := ⟨4,4,0,150200,47,12,36,21,0,1048576,⟨50140137,6726621,1226690⟩,⟨45822144,7062952,1288024⟩⟩
theorem c440_ok : c440.Checked 398470 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyTall -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c530 : Rule := ⟨5,3,0,150200,112,25,83,29,0,1048578,⟨331106456,60187848,0⟩,⟨271274758,62337414,0⟩⟩
theorem c530_ok : c530.Checked 411600 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c531 : Rule := ⟨5,3,1,150200,112,25,83,29,0,917505,⟨347502294,60509853,25142147⟩,⟨288256160,62670920,26040080⟩⟩
theorem c531_ok : c531.Checked 411600 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyHigh -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c532a : Rule := ⟨5,3,2,150200,111,25,82,32,0,599388,⟨363527000,91977000,0⟩,⟨305728000,94944000,0⟩⟩
theorem c532a_ok : c532a.Checked 411600 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c532b : Rule := ⟨5,3,2,150200,111,25,82,32,599389,786432,⟨546055000,713000,45632000⟩,⟨494144000,736000,47104000⟩⟩
theorem c532b_ok : c532b.Checked 411600 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyEnd -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c540 : Rule := ⟨5,4,0,150200,47,11,35,19,0,1179649,⟨43642346,5059218,2140782⟩,⟨39991142,5340286,2259714⟩⟩
theorem c540_ok : c540.Checked 398470 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c541 : Rule := ⟨5,4,1,150200,75,19,56,29,0,1048576,⟨188978849,26963717,4886142⟩,⟨171129882,27926706,5060647⟩⟩
theorem c541_ok : c541.Checked 398470 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyChoose -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
def Small (d y : ℕ) : Prop :=
  (y=2 ∧ 2 ≤ d ∧ d ≤ 3) ∨ (3 ≤ y ∧ y ≤ 4 ∧ y ≤ d ∧ d ≤ 5)
def cap (y : ℕ) := if y = 2 then 174581 else 150200
def charge (d y : ℕ) := if y = 2 then 14356 else if d = 5 ∧ y = 3 then 411600 else 398470
theorem choose_rule (hs : Small d y) (ha : a+y ≤ d) (hx : x ≤ limit d y a) :
    ∃ R : Rule, R.Checked (charge d y) ∧ R.d = d ∧ R.y = y ∧ R.a = a ∧
      R.cap = cap y ∧ R.lo ≤ x ∧ x ≤ R.hi := by
  unfold Small at hs
  have hy : y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases hy with rfl | rfl | rfl
  · have h₀ : (d = 2 ∧ a = 0) ∨ (d = 3 ∧ a = 0) ∨ (d = 3 ∧ a = 1) := by omega
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Rule.c220,Rule.c220_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c320,Rule.c320_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · by_cases hh : x ≤ 350000
      · exact ⟨Rule.c321a,Rule.c321a_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hh⟩
      exact ⟨Rule.c321b,Rule.c321b_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge hh,hx⟩
  · have h₀ : (d = 3 ∧ a = 0) ∨ (d = 4 ∧ a = 0) ∨ (d = 4 ∧ a = 1) ∨ (d = 5 ∧ a = 0) ∨ (d = 5 ∧ a = 1) ∨ (d = 5 ∧ a = 2) := by omega
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Rule.c330,Rule.c330_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c430,Rule.c430_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c431,Rule.c431_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c530,Rule.c530_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c531,Rule.c531_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · by_cases hh : x ≤ 599388
      · exact ⟨Rule.c532a,Rule.c532a_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hh⟩
      exact ⟨Rule.c532b,Rule.c532b_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge hh,hx⟩
  · have h₀ : (d = 4 ∧ a = 0) ∨ (d = 5 ∧ a = 0) ∨ (d = 5 ∧ a = 1) := by omega
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Rule.c440,Rule.c440_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c540,Rule.c540_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c541,Rule.c541_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyPiece -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
theorem height_ge (P : Panel) : jdeg P*d₀ ≤ ht P := by
  by_contra! h
  have he : jdeg P ≤ jdeg P - 1 := by
    refine jdeg_le.mpr fun d hd => ?_
    have hm := height_index hd
    unfold grade at hm
    unfold d₀ at *
    omega
  unfold d₀ at h
  omega
theorem cost_cap (hq : ∀ i, q i ≤ d+y) (ha : a+y ≤ d) :
    ∑ i, cost a y (q i) ≤ (d-a)*sites := by
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [mul_comm,← sum_const_push hi]
  refine sum_le_sum fun i _ => ?_
  have := hq i
  unfold cost
  omega
theorem level_arithmetic (ha : a+y ≤ d) {L T : ℕ}
    (hh : T ≤ L-d₀*(a+y)) (hx : d*d₀ ≤ L) (hc : T ≤ (d-a)*sites) :
    ∃ x ≤ limit d y a, d*d₀+x ≤ L ∧ T ≤ x+extra d y a := by
  refine ⟨min (L-d*d₀) (limit d y a),min_le_right ..,?_,?_⟩
  · exact (Nat.add_le_add_left (min_le_left ..) _).trans (Nat.add_sub_of_le hx).le
  unfold limit extra d₀ at *
  omega
theorem cost_level (ha : a+y ≤ d) (hq : ∀ i, q i ≤ d+y)
    (hh : ∑ i, cost a y (q i) ≤ ht P-d₀*(a+y)) (hu : jdeg P = d) :
    ∃ x ≤ limit d y a, d*d₀+x ≤ ht P ∧
      ∑ i, cost a y (q i) ≤ x+extra d y a := by
  have hx := height_ge P
  rw [hu] at hx
  exact level_arithmetic ha hh hx (cost_cap hq ha)
theorem via_rule (hg : GridData A f Γ) (hi : Irreducible P) (hs : Small d y)
    (hu : jdeg P = d) (hv : degreeOf 1 P = y) (hy : 0 < y)
    (he : degreeOf 3 P ≤ E) (hE : 2000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) (hq : ∀ i, q i ≤ d+y)
    (hr : ∑ i, rho d y (q i) ≤ cap y)
    (ha : a+y ≤ d) (hk : ∑ i, cost a y (q i) ≤ ht P-d₀*(a+y)) :
    Γ.card ≤ charge d y*E := by
  obtain ⟨x,hx,hd,hc⟩ := cost_level ha hq hk hu
  obtain ⟨R,hR,hd',hy',ha',hc',hlo,hhi⟩ := choose_rule hs ha hx
  refine hR.apply hg hi (hu.trans hd'.symm) (hv.trans hy'.symm)
    (hy.trans_eq hy'.symm) hh hz ?_ ?_ ?_ hlo hhi ?_ he hE
  · rw [hd',hy']; exact hq
  · rw [hd',hy',hc']; exact hr
  · rw [ha',hy',hd']; exact hc
  · rw [hd']; exact hd
theorem via_chip (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = d) (hv : degreeOf 1 P = y) (hy : 0 < y)
    (he : degreeOf 3 P+d ≤ E) (hE : 2000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) (hq : ∀ i, q i ≤ d+y)
    (hr : cap y ≤ ∑ i, rho d y (q i)) :
    Γ.card ≤ charge d y*E := by
  let D i := rho d y (q i)
  let T : ∀ i, Chip f Γ (A i) E (D i) := fun i =>
    Classical.choice (make_chip hi hu.le hv hy he hz (hh.vanish i))
  have hD (i : I) : D i ≤ 2 := by unfold D rho; have := hq i; omega
  unfold cap at hr
  unfold charge
  split
  next he =>
    rw [ite_eq_left he] at hr
    exact pure_31 T hg hD (by omega) hr
  next he =>
    rw [ite_eq_right he] at hr
    exact (pure_109 T hg hD (by omega) hr).trans (Nat.mul_le_mul_right _ (by split <;> decide))
theorem piece (hg : GridData A f Γ) (hi : Irreducible P)
    (hs : Small (jdeg P) (degreeOf 1 P))
    (he : degreeOf 3 P+jdeg P ≤ E) (hE : 2000000 ≤ E)
    (hz : Solves f Γ P) : Γ.card ≤ charge (jdeg P) (degreeOf 1 P)*E := by
  have hy : 0 < degreeOf 1 P := by unfold Small at hs; omega
  by_cases hs' : Γ.card ≤ 10*E+30
  · unfold charge
    split_ifs <;> omega
  obtain ⟨q,hq,hh⟩ := exact_profile A hi le_rfl hy
  rcases le_total (cap (degreeOf 1 P)) (∑ i, rho (jdeg P) (degreeOf 1 P) (q i)) with hr|hr
  · exact via_chip hg hi rfl rfl hy he hE hh hz hq hr
  obtain ⟨a,ha,hk⟩ := total_cost hg hh hi.ne_zero rfl (Nat.le_of_add_right_le he)
    (not_le.mp hs')
  exact via_rule hg hi hs rfl rfl hy (Nat.le_of_add_right_le he) hE hh hz hq hr ha hk
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyShift -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
open Switch
variable {J : Switch} {n : ℕ}
theorem rev_spec (h : J.Base) : J.rev.map2.Respects inc J.back := by
  refine ⟨fun a => (h.back_spec.ground a).symm,h.back_spec.x.symm,h.back_spec.z.symm,?_,?_⟩
  · change inc (J.B * uVar + -J.G) = inc J.F * J.back uVar
    rw [back_u,backU,map_add,map_mul,map_neg,← sub_eq_add_neg,mul_div_cancel₀ _ (inc_ne h.fn)]
  · change inc (J.F * (pderiv 2 J.B * uVar + J.B * vVar + pderiv 2 (-J.G)) -
      pderiv 2 J.F * (J.B * uVar + -J.G)) = inc J.F ^ 2 * J.back vVar
    rw [back_v,backV,backU]
    simp only [map_sub,map_add,map_mul,map_neg]
    have hf := inc_ne h.fn
    field_simp
    ring
theorem recover (h : J.Base) (hx : jdeg P+degreeOf 1 P ≤ n) :
    J.rev.map2.lift n (J.map2.lift n P) = J.F^n * (J.B^n * P) := by
  apply IsFractionRing.injective Panel FieldP
  have he := h.base_linear
  have hx' : jdeg (J.map2.lift n P)+degreeOf 1 (J.map2.lift n P) ≤ n :=
    (Nat.add_le_add (he.jet n P) (he.slope n P)).trans hx
  change inc _ = inc _
  rw [(rev_spec h).read hx',h.back_spec.read hx,map_mul,map_mul,map_pow,map_pow]
  change inc J.F ^ n * (J.back J.B^n * inc P) = _
  rw [fixed_base _ h.b]
theorem exact_slope (h : J.Base) (hn : P ≠ 0) (hx : jdeg P+degreeOf 1 P ≤ n) :
    degreeOf 1 (J.map2.lift n P) = degreeOf 1 P := by
  apply le_antisymm (h.base_linear.slope _ _)
  refine le_trans ?_ (h.revBase.base_linear.slope n _)
  rw [recover h hx,degreeOf_mul_eq (pow_ne_zero _ h.fn)
    (mul_ne_zero (pow_ne_zero _ h.bn) hn),degreeOf_mul_eq (pow_ne_zero _ h.bn) hn]
  omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyLawRow -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
namespace LawRow
abbrev vLaw : Law := MvPolynomial.X 1
variable {i : Fin 4} {F : Law} {n : ℕ} {d : Fin 4 →₀ ℕ}
def parts (i : Fin 4) : Law →ₐ[XField] Polynomial Law :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem parts_free (hw : degreeOf i F = 0) : parts i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(parts i).toRingHom)
    (f₂:=(Polynomial.C : Law →+* Polynomial Law)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (parts i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change parts i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [parts,aeval_X,ite_eq_right h]
theorem parts_at (i : Fin 4) (F : Law) :
    (parts i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,parts,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem parts_mono (i : Fin 4) (d : Fin 4 →₀ ℕ) (c : XField) :
    parts i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,parts_free hw,map_pow,parts,aeval_X,ite_eq_left rfl]
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → Polynomial Law) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem parts_support (h : d ∈ ((parts i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem parts_clean (i : Fin 4) (F : Law) (n : ℕ) :
    degreeOf i ((parts i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := parts_support hd
  exact Finsupp.erase_same.le
theorem parts_degree (i : Fin 4) (F : Law) : (parts i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := parts_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
theorem parts_other (F : Law) (i e : Fin 4) (n : ℕ) :
    degreeOf e ((parts i F).coeff n) ≤ degreeOf e F := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨f,hf,_,rfl⟩ := parts_support hd
  by_cases h : e = i
  · rw [h,Finsupp.erase_same]; omega
  rw [Finsupp.erase_ne h]
  exact monomial_le_degreeOf e hf
theorem parts_nonzero {F : Law} {i : Fin 4} (h : F ≠ 0) :
    ∃ n, (parts i F).coeff n ≠ 0 := by
  by_contra! hh
  have he : parts i F = 0 := by apply Polynomial.ext; intro n; simp only [hh,Polynomial.coeff_zero]
  exact h ((parts_at i F).symm.trans (by rw [he,Polynomial.eval_zero]))
theorem parts_add (F G : Law) (i : Fin 4) (n : ℕ) :
    (parts i (F+G)).coeff n = (parts i F).coeff n + (parts i G).coeff n := by
  rw [map_add,Polynomial.coeff_add]
theorem parts_mul {G : Law} (F : Law) (h : degreeOf i G = 0) (n : ℕ) :
    (parts i (F*G)).coeff n = (parts i F).coeff n * G := by
  rw [map_mul,parts_free h,Polynomial.coeff_mul_C]
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Law} {x w d y n m : ℕ}
abbrev Cells (w y : ℕ) := Fin w ⊕ Fin y
def spin (P Q : Law) (i : Cells w y) : Law :=
  match i with
  | .inl a => vLaw^a.val*P
  | .inr a => vLaw^a.val*Q
def ix (i : Cells w y) := (finSumFinEquiv i).val
def mat (P Q : Law) (w y : ℕ) : Matrix (Cells w y) (Cells w y) Law :=
  Matrix.of fun i j => (parts 1 (spin P Q i)).coeff (ix j)
theorem entry (i j : Cells w y) :
    mat P Q w y i j = (parts 1 (spin P Q i)).coeff (ix j) := rfl
theorem rank_v (P : Law) (n : ℕ) : degreeOf 1 (vLaw^n*P) ≤ n+degreeOf 1 P := by
  refine (degreeOf_mul_le ..).trans ?_
  refine Nat.add_le_add_right ((degreeOf_pow_le ..).trans ?_) _
  simp [vLaw]
theorem short (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (parts 1 (spin P Q i)).natDegree < w+y := by
  refine lt_of_le_of_lt (parts_degree ..) ?_
  cases i with
  | inl a => exact lt_of_le_of_lt (rank_v ..) (by omega)
  | inr a => exact lt_of_le_of_lt (rank_v ..) (by omega)
theorem write_row (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (∑ j : Cells w y, mat P Q w y i j * vLaw^(ix j)) = spin P Q i := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' (parts 1 (spin P Q i)) (short hp hq i)
  have he := congrArg (Polynomial.eval vLaw) hh
  rw [parts_at] at he
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] at he
  rw [← Fin.sum_univ_eq_sum_range] at he
  rw [← Equiv.sum_comp finSumFinEquiv] at he
  exact he.symm
theorem dependence (hd : (mat P Q w y).det = 0) :
    ∃ u : Cells w y → Law, u ≠ 0 ∧ (∀ i, degreeOf 1 (u i) = 0) ∧
      u ᵥ* mat P Q w y = 0 := by
  obtain ⟨z,hz,hz'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  obtain ⟨n,hn⟩ := parts_nonzero (i := 1) hi
  refine ⟨fun j => (parts 1 (z j)).coeff n,fun h => hn (congrFun h i),
    fun _ => parts_clean ..,?_⟩
  ext j : 1
  have ht := congrArg (fun f => (parts 1 f).coeff n) (congrFun hz' j)
  simp only [vecMul,dotProduct,Pi.zero_apply,map_sum,slot_sum,map_zero,Polynomial.coeff_zero] at ht ⊢
  rw [← ht]
  exact sum_congr rfl fun k _ => (parts_mul (z k) (parts_clean ..) n).symm
def collapse (u : Fin n → Law) := ∑ i, u i * vLaw^i.val
theorem read_collapse {u : Fin n → Law} (h : ∀ i, degreeOf 1 (u i) = 0)
    (j : Fin n) : (parts 1 (collapse u)).coeff j.val = u j := by
  rw [collapse,map_sum,slot_sum,sum_eq_single_of_mem j (mem_univ _)]
  · rw [map_mul,parts_free (h _),map_pow,vLaw,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro i _ hi
  rw [map_mul,parts_free (h _),map_pow,vLaw,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow]
  split
  next he => exact False.elim (hi (by omega))
  rfl
theorem collapse_zero {u : Fin n → Law} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hh : collapse u = 0) (j : Fin n) : u j = 0 := by
  rw [← read_collapse h j,hh,map_zero,Polynomial.coeff_zero]
theorem collapse_degree {u : Fin n → Law} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hn : 0 < n) : degreeOf 1 (collapse u) < n := by
  rw [collapse,degreeOf_eq_sup]
  apply lt_of_le_of_lt (b := n-1) _ (by omega)
  refine Finset.sup_le_iff.mpr fun t ht => ?_
  obtain ⟨i,_,hm⟩ := mem_biUnion.mp (support_sum ht)
  have he := rank_v (u i) i.val
  rw [mul_comm, h i] at he
  exact (monomial_le_degreeOf 1 hm).trans (by omega)
theorem det_ne (hi : Irreducible P) (hp : degreeOf 1 P = y) (hy : 0 < y)
    (hq : degreeOf 1 Q ≤ w) (hn : ¬P ∣ Q) : (mat P Q w y).det ≠ 0 := by
  intro hd
  obtain ⟨u,hu,hv,hm⟩ := dependence hd
  have h₀ : ∑ i, u i * spin P Q i = 0 := by
    simp_rw [← write_row hp.le hq,mul_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul]
    exact mul_eq_zero_of_left (congrFun hm j) _
  have he : collapse (u ∘ Sum.inl)*P + collapse (u ∘ Sum.inr)*Q = 0 := by
    rw [Fintype.sum_sum_type] at h₀
    simpa only [collapse,sum_mul,mul_assoc,Function.comp_apply,spin] using h₀
  have hl : P ∣ collapse (u ∘ Sum.inr)*Q := by
    rw [show collapse (u ∘ Sum.inr)*Q = -(collapse (u ∘ Sum.inl)*P) from
      eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_left ..)
  have hr := (irreducible_iff_prime.mp hi).dvd_or_dvd hl |>.resolve_right hn
  have h₂ (i : Fin y) : degreeOf 1 ((u ∘ Sum.inr) i) = 0 := hv _
  have hz : collapse (u ∘ Sum.inr) = 0 := by
    by_contra h
    have hh : degreeOf 1 P ≤ degreeOf 1 (collapse (u ∘ Sum.inr)) := by
      obtain ⟨G,hG⟩ := hr
      rw [hG] at h ⊢
      rw [degreeOf_mul_eq hi.ne_zero (right_ne_zero_of_mul h)]
      omega
    rw [hp] at hh
    exact (collapse_degree h₂ hy).not_ge hh
  rw [hz,zero_mul,add_zero] at he
  have hz' := (mul_eq_zero.mp he).resolve_right hi.ne_zero
  exact hu (funext fun i => by
    cases i with
    | inl j => exact collapse_zero (u := u ∘ Sum.inl) (fun _ => hv _) hz' j
    | inr j => exact collapse_zero h₂ hz j)
theorem det_zero {R : Type} [CommRing R] [IsDomain R] (f : Law →+* R)
    (hy : 0 < y) (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (h₀ : f P = 0)
    (h₁ : f Q = 0) : f (mat P Q w y).det = 0 := by
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun j => f vLaw ^ ix j,?_,?_⟩
  · intro he
    have hh := congrFun he (finSumFinEquiv.symm ⟨0,by omega⟩)
    simp [ix] at hh
  ext i : 1
  have hz := congrArg f (write_row hp hq i)
  have hs : f (spin P Q i) = 0 := by cases i <;> simp [spin,h₀,h₁]
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.zero_apply,
      map_sum,map_mul,map_pow,hs] at hz
  exact hz
def raw (P Q : Law) (i : Cells w y) : Law := Sum.elim (fun _ => P) (fun _ => Q) i
def tilt (i : Cells w y) : ℕ := Sum.elim Fin.val Fin.val i
theorem spin_eq (i : Cells w y) : spin P Q i = vLaw^(tilt i) * raw P Q i := by
  cases i <;> rfl
theorem seed_bound (i j : Cells w y) :
    degreeOf 2 (mat P Q w y i j) ≤ degreeOf 2 (raw P Q i) := by
  rw [entry,spin_eq]
  refine (parts_other ..).trans ((degreeOf_mul_le ..).trans ?_)
  refine (Nat.add_le_add_right (degreeOf_pow_le ..) _).trans ?_
  simp [vLaw,degreeOf_X_of_ne]
variable {i : Fin 4} {B J : ℕ}
theorem term_degree (h : ∀ σ : Equiv.Perm (Cells w y),
    (∀ j, mat P Q w y (σ j) j ≠ 0) → ∑ j, degreeOf i (mat P Q w y (σ j) j) ≤ n) :
    degreeOf i (mat P Q w y).det ≤ n := by
  rw [Matrix.det_apply']
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun σ _ => ?_)
  by_cases hh : ∀ j, mat P Q w y (σ j) j ≠ 0
  · refine (degreeOf_mul_le ..).trans ?_
    rw [← map_intCast (MvPolynomial.C : XField →+* Law),degreeOf_C,zero_add]
    exact (degreeOf_prod_le ..).trans (h σ hh)
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  rw [prod_eq_zero (f := fun i => mat P Q w y (σ i) i) (mem_univ j) hj,mul_zero,degreeOf_zero]
  exact Nat.zero_le _
theorem term_raw (c : Law → ℕ) (P Q : Law) (w y : ℕ) :
    ∑ i : Cells w y, c (raw P Q i) = w*c P + y*c Q := by
  rw [Fintype.sum_sum_type]
  simp [raw]
theorem degree_V (P Q : Law) (w y : ℕ) : degreeOf 1 (mat P Q w y).det = 0 := by
  refine Nat.eq_zero_of_le_zero (term_degree fun σ _ => ?_)
  simp only [entry,parts_clean,sum_const_zero,le_refl]
theorem degree_Z (hp : degreeOf 2 P ≤ n) (hq : degreeOf 2 Q ≤ m) :
    degreeOf 2 (mat P Q w y).det ≤ y*m+w*n := by
  refine term_degree fun σ _ => ?_
  have hh := sum_le_sum (s := (univ : Finset (Cells w y))) fun j _ =>
    seed_bound (P := P) (Q := Q) (σ j) j
  rw [Equiv.sum_comp σ (fun i => degreeOf 2 (raw P Q i)),term_raw] at hh
  rw [Nat.add_comm]
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_left w hp) (Nat.mul_le_mul_left y hq))
end Syl
end LawRow
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyAffine -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
abbrev FieldL := FractionRing Law
abbrev readLaw := algebraMap Law FieldL
abbrev scalar : XField →+* FieldL := readLaw.comp MvPolynomial.C
def symbol (i : Fin 4) := readLaw (MvPolynomial.X i)
abbrev read : Panel →+* FieldL := readLaw.comp embed
theorem readLaw_ne (h : H ≠ 0) : readLaw H ≠ 0 :=
  (map_ne_zero_iff readLaw (IsFractionRing.injective ..)).mpr h
theorem read_ne (h : P ≠ 0) : read P ≠ 0 := readLaw_ne (embed_ne h)
theorem read_u : read uVar = symbol 0 := by rw [read,RingHom.comp_apply,embed_U]; rfl
theorem read_v : read vVar = symbol 1 := by rw [read,RingHom.comp_apply,embed_V]; rfl
theorem read_z : read zVar = symbol 3 := by rw [read,RingHom.comp_apply,embed_Z]; rfl
def lawAt (u v : FieldL) : Law →+* FieldL :=
  eval₂Hom scalar ![u,v,symbol 2,symbol 3]
def seedAt (u v : FieldL) : Law →+* FieldL :=
  eval₂Hom scalar ![u,v,symbol 3,symbol 3^p]
def panelAt (u v : FieldL) : Panel →+* FieldL := (lawAt u v).comp embed
@[simp] theorem lawAt_C (u v : FieldL) (a : XField) :
    lawAt u v (MvPolynomial.C a) = scalar a := eval₂Hom_C ..
@[simp] theorem lawAt_X (u v : FieldL) (j : Fin 4) :
    lawAt u v (MvPolynomial.X j) = ![u,v,symbol 2,symbol 3] j := eval₂Hom_X' ..
@[simp] theorem seedAt_C (u v : FieldL) (a : XField) :
    seedAt u v (MvPolynomial.C a) = scalar a := eval₂Hom_C ..
@[simp] theorem seedAt_X (u v : FieldL) (j : Fin 4) :
    seedAt u v (MvPolynomial.X j) = ![u,v,symbol 3,symbol 3^p] j := eval₂Hom_X' ..
theorem panelAt_u (u v : FieldL) : panelAt u v uVar = u := by
  rw [panelAt,RingHom.comp_apply,embed_U,lawAt_X]; rfl
theorem panelAt_v (u v : FieldL) : panelAt u v vVar = v := by
  rw [panelAt,RingHom.comp_apply,embed_V,lawAt_X]; rfl
theorem panelAt_x (u v : FieldL) : panelAt u v xVar = read xVar := by
  rw [panelAt,read,RingHom.comp_apply,RingHom.comp_apply,embed_X,lawAt_C];rfl
theorem panelAt_z (u v : FieldL) : panelAt u v zVar = read zVar := by
  rw [panelAt,RingHom.comp_apply,embed_Z,lawAt_X,read_z];rfl
theorem panelAt_C (u v : FieldL) (a : L) : panelAt u v (MvPolynomial.C a) = read (MvPolynomial.C a) := by
  rw [panelAt,read,RingHom.comp_apply,RingHom.comp_apply,embed_C,lawAt_C];rfl
theorem panelAt_fixed (u v : FieldL) (hp : jdeg P = 0) : panelAt u v P = read P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have hx := (jdeg_index hd).trans hp.le
  rw [monomial4,show d 0 = 0 by omega,show d 1 = 0 by omega,pow_zero,pow_zero]
  simp only [map_mul,map_one,map_pow,panelAt_x,panelAt_z,panelAt_C]
end Line
end Tiny
end Pressure
end Quartz72
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyPack -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
variable {u v c b : FieldL}
theorem law_monomial {T : Type} [CommRing T] (f : XField →+* T) (d : Exp) (a : XField)
    (u v x z : T) : eval₂Hom f ![u,v,x,z] (monomial d a) =
    f a * (u^d 0*v^d 1*x^d 2*z^d 3) := by
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
  rfl
theorem pack_row {T : Type} [CommRing T] (f : XField →+* T) (d : Exp) (a : XField)
    (u v x z : T) : eval₂Hom f ![u,v,x,z] (monomial (packExp d) a) =
    eval₂Hom f ![u,v,z,z^p] (monomial d a) := by
  rw [law_monomial,law_monomial,packExp0,packExp1,packExp2,packExp3,pow_zero,mul_one,
    tag,pow_add,pow_mul,mul_assoc (u ^ d 0 * v ^ d 1)]
theorem law_pack (H : Law) (u v : FieldL) :
    lawAt u v (pack H) = seedAt u v H := by
  rw [pack,reindex,map_sum]
  conv_rhs => rw [H.as_sum,map_sum]
  exact sum_congr rfl fun d _ => pack_row scalar d (H.coeff d) u v (symbol 2) (symbol 3)
theorem law_fixed (v : FieldL) (hv : degreeOf 1 H = 0) :
    lawAt (symbol 0) v H = readLaw H := by
  apply MvPolynomial.hom_congr_vars (f₁:=lawAt (symbol 0) v)
    (f₂:=readLaw) (p₁:=H) _ _ rfl
  · ext c : 1
    exact lawAt_C _ _ c
  intro j hj _
  have h : j ≠ 1 := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hv
  rw [lawAt_X]
  fin_cases j <;> first | rfl | contradiction
theorem seed_ne (v : FieldL) (hn : H ≠ 0) (hv : degreeOf 1 H = 0)
    (ha : degreeOf 2 H < p) : seedAt (symbol 0) v H ≠ 0 := by
  rw [← law_pack,law_fixed _ (Nat.eq_zero_of_le_zero ((pack_degree1 H).trans hv.le))]
  exact readLaw_ne (pack_ne ha hn)
theorem along_aux {T : Type} [Field T] (f : XField →+* T) (a c b x z : T)
    (hh : ∀ u, eval₂Hom f ![u,c*u+b,x,z] H = 0) :
    OnLine H (eval₂Hom f ![a,c*a+b,x,z]) := by
  let ρ : Law →+* T := eval₂Hom f ![a,c*a+b,x,z]
  have hm : ρ.comp MvPolynomial.C = f := by
    ext t : 1
    exact eval₂Hom_C ..
  refine ⟨c,b,?_,?_⟩
  · rw [eval₂Hom_X',eval₂Hom_X'];rfl
  intro u
  rw [hm,eval₂Hom_X',eval₂Hom_X']
  exact hh u
theorem along (hh : ∀ u, seedAt u (c*u+b) H = 0) :
    OnLine H (seedAt (symbol 0) (c*symbol 0+b)) :=
  along_aux scalar (symbol 0) c b (symbol 3) (symbol 3 ^ p) hh
end Line
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyObstruct -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
variable {u v c b : FieldL}
theorem eliminated (hi : Irreducible H) (hv : degreeOf 1 H = y) (hy : 0 < y)
    (ha : degreeOf 2 H ≤ a) (hR : ¬H ∣ G) (hvR : degreeOf 1 G ≤ w)
    (haR : degreeOf 2 G ≤ n) :
    ∃ D : Law, D ≠ 0 ∧ degreeOf 1 D = 0 ∧ degreeOf 2 D ≤ y*n+w*a ∧
      ∀ ρ : Law →+* FieldL, ρ H = 0 → ρ G = 0 → ρ D = 0 :=
  ⟨(LawRow.Syl.mat H G w y).det,LawRow.Syl.det_ne hi hv hy hvR hR,
    LawRow.Syl.degree_V ..,LawRow.Syl.degree_Z ha haR,
    fun ρ => LawRow.Syl.det_zero ρ hy hv.le hvR⟩
theorem obstruction (line : LineLaw) (hi : Irreducible H)
    (hx : jetDegree H = 5) (hv : degreeOf 1 H = 3) (ha : degreeOf 2 H ≤ 11000)
    (hh : ∀ u, seedAt u (c*u+b) H = 0) : False := by
  obtain ⟨R,hR,hvR,haR,hG⟩ := line hi hx hv ha
  obtain ⟨D,hn,hd,he,hf⟩ := eliminated hi hv (by decide) ha hR hvR haR
  let ρ := seedAt (symbol 0) (c*symbol 0+b)
  exact seed_ne _ hn hd (he.trans_lt (by decide)) (hf ρ
    (hh (symbol 0)) (hG ρ (along hh)))
end Line
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyRoot -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
theorem piece_linear {i : Fin 4} (hi : degreeOf i P ≤ 1) :
    P = (parts i P).coeff 0 + (parts i P).coeff 1 * MvPolynomial.X i := by
  have hh : (parts i P).natDegree < 2 := Nat.lt_succ_of_le ((parts_degree i P).trans hi)
  conv_lhs => rw [← parts_at i P,Polynomial.eval_eq_sum_range' hh]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
theorem coeff_free {i : Fin 4} (hi : i = 0 ∨ i = 1) (hp : jdeg P ≤ 1) :
    jdeg ((parts i P).coeff 1) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply jdeg_le.mpr
  intro t ht
  obtain ⟨e,he,hv,rfl⟩ := parts_support ht
  have hh := (jdeg_index he).trans hp
  rcases hi with rfl|rfl <;> simp <;> omega
theorem constant_low (hp : jdeg P ≤ 1) : jdeg ((parts 1 P).coeff 0) ≤ 1 := by
  apply jdeg_le.mpr
  intro t ht
  obtain ⟨e,he,hv,rfl⟩ := parts_support ht
  have hh := (jdeg_index he).trans hp
  simp
  omega
theorem line_root (hp : jdeg P ≤ 1) (hv : degreeOf 1 P = 1) :
    ∃ c b : FieldL, ∀ u, panelAt u (c*u+b) P = 0 := by
  let R := (parts 1 P).coeff 0
  let V := (parts 1 P).coeff 1
  let U := (parts 0 R).coeff 1
  let T₀ := (parts 0 R).coeff 0
  have hR : jdeg R ≤ 1 := constant_low hp
  have hV : jdeg V = 0 := coeff_free (Or.inr rfl) hp
  have hU : jdeg U = 0 := coeff_free (Or.inl rfl) hR
  have hZ : jdeg T₀ = 0 := by
    have h₀ := parts_clean 0 R 0
    have h₁ := (parts_other R 0 1 0).trans (parts_clean 1 P 0).le
    apply Nat.eq_zero_of_le_zero
    apply jdeg_le.mpr
    intro e he
    exact Nat.add_le_add (degreeOf_le_iff.mp h₀.le e he) (degreeOf_le_iff.mp h₁ e he)
  have hne : P ≠ 0 := by rintro rfl; simp at hv
  have hnv : read V ≠ 0 := read_ne (show V ≠ 0 by unfold V;rw [← hv];exact part_exists _ hne)
  have hs : P = R + V * vVar := piece_linear hv.le
  have hr : R = T₀ + U * uVar := piece_linear ((degree0 R).trans hR)
  refine ⟨-read U / read V,-read T₀ / read V,?_⟩
  intro u
  rw [hs,hr,map_add,map_mul,map_add,map_mul,panelAt_u,panelAt_v,
    panelAt_fixed _ _ hZ,panelAt_fixed _ _ hU,panelAt_fixed _ _ hV]
  field_simp
  ring
end Line
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyProduct -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
open Switch
theorem rev_rev (J : Switch) : J.rev.rev = J := by
  cases J
  simp [Switch.rev]
theorem product (hj : J.Base) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hb : jdeg (P*Q)+degreeOf 1 (P*Q) ≤ n) :
    J.map2.lift (jdeg P+degreeOf 1 P) P ∣ J.map2.lift n (P*Q) := by
  have ha : J.map2.Respects inc J.rev.back := by simpa only [rev_rev] using rev_spec hj.revBase
  let i := jdeg P+degreeOf 1 P
  have h : i + (jdeg Q+degreeOf 1 Q) ≤ n := by
    rw [show jdeg (P*Q) = jdeg P+jdeg Q from weightedTotalDegree_mul _ _ _ hp hq,
      degreeOf_mul_eq hp hq] at hb
    unfold i
    omega
  have hQ : jdeg Q+degreeOf 1 Q ≤ n-i := by omega
  refine ⟨J.map2.lift (n-i) Q, ?_⟩
  apply IsFractionRing.injective Panel FieldP
  change inc _ = inc _
  rw [ha.read hb,map_mul,map_mul,ha.read le_rfl,ha.read hQ,
    show inc J.map2.D^n = inc J.map2.D^i * inc J.map2.D^(n-i)
      by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  unfold i
  ring
def legal (P : Panel) : Prop :=
  ∀ C : Panel, C ∣ P → jdeg C ≤ 1 → degreeOf 1 C = 1 → False
theorem raw_vanish {b : XField} (hb : b ≠ 0)
    (he : embed P = MvPolynomial.C b * pack H)
    (hj : J.Base) {u v : FieldL}
    (hs : panelAt u v (J.F^n * (J.B^n*P)) = 0) : seedAt u v H = 0 := by
  rw [map_mul,map_mul,map_pow,map_pow,panelAt_fixed _ _ hj.f,panelAt_fixed _ _ hj.b] at hs
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
    (pow_ne_zero _ (read_ne hj.fn)))).resolve_left (pow_ne_zero _ (read_ne hj.bn))
  rw [panelAt,RingHom.comp_apply,he,map_mul,law_pack,lawAt_C] at hh
  exact (mul_eq_zero.mp hh).resolve_left (readLaw_ne (C_ne_zero.mpr hb))
end Line
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyExclude -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
theorem no_line (line : LineLaw) (hi : Irreducible H)
    (hx : jetDegree H = 5) (hv : degreeOf 1 H = 3) (ha : degreeOf 2 H ≤ 11000)
    {b : XField} (hb : b ≠ 0) (he : embed P = MvPolynomial.C b * pack H)
    (hj : J.Base) (hn : P ≠ 0) (hk : jdeg P + degreeOf 1 P ≤ n) :
    legal (J.map2.lift n P) := by
  intro Q hq hu hv'
  let U := J.rev.map2.lift (jdeg Q+degreeOf 1 Q) Q
  have hd := hj.lift_ne hn hk
  obtain ⟨W,hW⟩ := hq
  have hq' : Q*W ≠ 0 := hW ▸ hd
  have hm := hj.base_linear
  have hc : jdeg (Q*W)+degreeOf 1 (Q*W) ≤ n := by
    rw [← hW]
    exact (Nat.add_le_add (hm.jet _ _) (hm.slope _ _)).trans hk
  have h₁ : U ∣ J.F^n * (J.B^n*P) := by
    rw [← recover hj hk,hW]
    exact product hj.revBase (left_ne_zero_of_mul hq') (right_ne_zero_of_mul hq') hc
  have h₂ : degreeOf 1 U = 1 :=
    (exact_slope hj.revBase (left_ne_zero_of_mul hq') le_rfl).trans hv'
  obtain ⟨c,t,hct⟩ := line_root ((hj.revBase.base_linear.jet _ _).trans hu) h₂
  apply obstruction (c := c) (b := t) line hi hx hv ha
  intro u
  apply raw_vanish hb he hj (n := n)
  have hm := map_dvd (panelAt u (c*u+t)) h₁
  rwa [hct u,zero_dvd_iff] at hm
end Line
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyExact -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
theorem tag_unique (hm : degreeOf 2 H < p) :
    Set.InjOn packExp (H.support : Set Exp4) := by
  intro u hu v hv he
  have hs (j : Fin 4) := DFunLike.congr_fun he j
  have h₀ := hs 0
  have h₁ := hs 1
  have h₃ := hs 3
  simp only [packExp0,packExp1,packExp3] at h₀ h₁ h₃
  exact tag_inj (i := v 0) (j := v 1) hm (mem_filter.mpr ⟨hu,h₀,h₁⟩)
    (mem_filter.mpr ⟨hv,rfl,rfl⟩) h₃
theorem exact_pack (hm : degreeOf 2 H < p) : degreeOf 1 (pack H) = degreeOf 1 H := by
  apply le_antisymm (pack_degree1 H)
  apply degreeOf_le_iff.mpr
  intro u hu
  have hc := reindex_coeff (H := H) (tag_unique hm) hu
  have he : packExp u ∈ (pack H).support :=
    mem_support_iff.mpr (hc.trans_ne (mem_support_iff.mp hu))
  simpa only [packExp1] using monomial_le_degreeOf 1 he
theorem lifted_slope {b : XField} (hb : b ≠ 0) (he : embed P = MvPolynomial.C b * pack H)
    (hm : degreeOf 2 H < p) (hn : H ≠ 0) (hs : degreeOf 1 P ≤ degreeOf 1 (pack H)) :
    degreeOf 1 P = degreeOf 1 H := by
  have hv := embed_deg P 1
  rw [he,degreeOf_mul_eq (C_ne_zero.mpr hb) (pack_ne hm hn),degreeOf_C,zero_add] at hv
  exact (le_antisymm hs hv).trans (exact_pack hm)
end Line
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyLight -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Sheet
variable {P Q : Panel} {H : Law} {J : Switch}
variable {r : I → K} {g F f : Decoders} {t Γ Δ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E z d y n b e : ℕ}
theorem entries_five_low (hn : H ≠ 0) (hm : degreeOf 3 H = 0) (he : seedDegree H ≤ e)
    (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1) : entries e H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := jetsSmall_exists _ (jetsSmall_index hx hv d hd)
  have hh := slice_low_ne hm hd
  let P := slice H (d 0) (d 1)
  have ht : P.natDegree < e+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : entries e H (i,⟨P.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [entries,hi,jetIndex] at hv'
  exact hv'
theorem low_quadratic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1)
    (hm : degreeOf 3 H = 0) (hx : jetDegree H ≤ 2)
    (hc : Counts g Γ H) : Γ.card ≤ 4286 * seedDegree H + 23 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Allowed f l (anchor i) (symbol r i) (seedDegree H) := by
    exact allowed_of_value5 (f := f) (a := l) (entries_five_low hn hm le_rfl hx hv)
      (fun z => entries_apply le_rfl hx hv (hc z z.property)) _ _
  unfold Allowed at ht
  choose A hx hy hw using ht
  exact h.station_count hΓ A hx hy fun z hz i => hw i ⟨z,hz⟩
def Light (f : K → Polynomial L) (Γ : Finset K) : Prop :=
  ∀ {Δ : Finset K}, Δ ⊆ Γ → ∀ {P : Panel}, P ≠ 0 → degreeOf 1 P ≤ 1 → jdeg P ≤ 2 →
    Solves f Δ P → Δ.card ≤ 4286*(degreeOf 3 P+2)+23
theorem light (ht : Transfer J f g t) (h : Input r g t B V F a w) :
    Light (raw f) t := by
  intro Δ hs P hn hv hu hf
  let Q := J.map2.lift (jdeg P+degreeOf 1 P) P
  have hc := ht.toBase.base_linear
  have hd : degreeOf 3 Q ≤ degreeOf 3 P+2 :=
    (ht.toBase.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans
      (Nat.add_le_add_left hu _)
  have hq : Q ≠ 0 := ht.toBase.lift_ne hn le_rfl
  have he := low_quadratic h hs (place_ne hq)
    ((place_deg₁ _).trans ((hc.slope _ _).trans hv)) (place_deg₃ _)
    ((place_jdeg _).trans ((hc.jet _ _).trans hu)) (place_count (ht.back hs hf))
  exact he.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ ((place_seed _).trans hd)) _)
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyCost -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {Δ Ω : Finset K} {n z a b h e : ℕ}
structure FieldData (A : I → Frame) (f : K → Polynomial L) (Γ : Finset K) : Prop where
  grid : GridData A f Γ
  low : Light f Γ
  weak : ∀ E, 42614129160 ≤ E → WeakPrices f Γ E
theorem FieldData.mono (h : FieldData A f Γ) (hΔ : Δ ⊆ Γ) : FieldData A f Δ :=
  ⟨h.grid.mono hΔ,fun {_} hs => h.low (hs.trans hΔ),
    fun E hE {_} hs => h.weak E hE (hs.trans hΔ)⟩
def weight (P : Panel) := degreeOf 3 P + 2000000*degreeOf 1 P
theorem weight_mul (hp : P ≠ 0) (hq : Q ≠ 0) : weight (P*Q) = weight P+weight Q := by
  rw [weight,weight,weight,degreeOf_mul_eq hp hq,degreeOf_mul_eq hp hq]
  omega
theorem find_slope (hv : 0 < degreeOf 1 P) :
    ∃ Q : Panel, Q ∣ P ∧ Irreducible Q ∧ 0 < degreeOf 1 Q := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hv
  | unit u hu =>
    have he := deg_dvd 1 (hu.dvd : u ∣ (1 : Panel)) one_ne_zero
    simp at he
    omega
  | mul Q J hQ hJ ih =>
    rw [degreeOf_mul_eq hJ.ne_zero hQ] at hv
    by_cases he : 0 < degreeOf 1 J
    · exact ⟨J,dvd_mul_right ..,hJ,he⟩
    obtain ⟨R,hR,hi,hr⟩ := ih (by omega)
    exact ⟨R,dvd_mul_of_dvd_right hR _,hi,hr⟩
theorem split_solves (hs : Solves f Γ (P*Q)) :
    ∃ Δ ⊆ Γ, ∃ Ω ⊆ Γ, Solves f Δ P ∧ Solves f Ω Q ∧ Δ.card+Ω.card=Γ.card := by
  let Δ := Γ.filter fun z => sample (f z) (label z) P = 0
  let Ω := Γ.filter fun z => ¬sample (f z) (label z) P = 0
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hΩ : Ω ⊆ Γ := filter_subset ..
  refine ⟨Δ,hΔ,Ω,hΩ,fun _ hz => (mem_filter.mp hz).2,?_,card_filter_add_card_filter_not _⟩
  intro z hz
  have he := hs z (hΩ hz)
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (mem_filter.mp hz).2
theorem scalar (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hu : jdeg P ≤ 5) (hv : degreeOf 1 P = 0) (hz : 14356 ≤ z) :
    Γ.card ≤ z*weight P+1024 := by
  have hc := hg.grid.values (Subset.refl _) hn hv ((degree0 P).trans hu) le_rfl
    (by decide) (by decide) hf
  have hh := Nat.mul_le_mul_right (weight P) hz
  unfold weight at *
  omega
theorem strong (hg : FieldData A f Γ) (hi : Irreducible P) (hf : Solves f Γ P)
    (hs : Small (jdeg P) (degreeOf 1 P)) (hz : 14356 ≤ z)
    (hh : 2 < degreeOf 1 P → 398470 ≤ z)
    (hw : jdeg P = 5 → degreeOf 1 P = 3 → 411600 ≤ z) :
    Γ.card ≤ z*weight P := by
  have hp : 2 ≤ degreeOf 1 P ∧ jdeg P ≤ 5 := by unfold Small at hs;omega
  have hc : charge (jdeg P) (degreeOf 1 P) ≤ z := by unfold charge;split_ifs <;> omega
  refine (piece hg.grid hi hs ?_ ?_ hf).trans (Nat.mul_le_mul_right _ hc)
  · unfold weight;omega
  unfold weight;omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyNear -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {Δ Ω : Finset K} {n z a b h e : ℕ}
theorem near_prime (hg : FieldData A f Γ) (hi : Irreducible P) (hf : Solves f Γ P)
    (hp : 0 < degreeOf 1 P) (hv : degreeOf 1 P ≤ 4)
    (hu : jdeg P ≤ degreeOf 1 P+1) (hz : 14356 ≤ z)
    (hh : 2 < degreeOf 1 P → 398470 ≤ z) :
    Γ.card ≤ z*weight P := by
  by_cases h₁ : degreeOf 1 P = 1
  · have hc := hg.low (Subset.refl _) hi.ne_zero h₁.le (by omega) hf
    refine le_trans ?_ (Nat.mul_le_mul_right (weight P) hz)
    unfold weight;omega
  have hm := degree1 P
  exact strong hg hi hf (by unfold Small; omega) hz hh (by omega)
theorem near_count (n : ℕ) (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (he : degreeOf 1 P = n) (hv : n ≤ 4) (hu : jdeg P ≤ n+1) (hz : 14356 ≤ z)
    (hh : 2 < n → 398470 ≤ z) : Γ.card ≤ z*weight P+1024 := by
  induction n using Nat.strong_induction_on generalizing Γ P with
  | ind n ih =>
    by_cases hp : 0 < degreeOf 1 P
    · obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope hp
      have hR := right_ne_zero_of_mul hn
      have hm := degree1 Q
      have hk := degree1 R
      rw [degreeOf_mul_eq hi.ne_zero hR] at he
      rw [show jdeg (Q*R) = jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
      obtain ⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩ := split_solves hf
      have hc := near_prime (hg.mono hΔ) hi h₁ hQ (by omega) (by omega) hz (by omega)
      have hd := ih (degreeOf 1 R) (by omega) (hg.mono hΩ) hR h₂ rfl (by omega)
        (by omega) (by omega)
      rw [weight_mul hi.ne_zero hR,mul_add]
      omega
    exact scalar hg hn hf (by omega) (by omega) hz
theorem near_pair (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P ≤ 2) (hu : jdeg P ≤ 3) :
    Γ.card ≤ 14356*weight P+(if degreeOf 1 P ≤ 1 then 413200000000000 else 1024) := by
  by_cases hp : degreeOf 1 P ≤ 1
  · let E := max 42614129160 (degreeOf 3 P + 3)
    have ht : 42614129160 ≤ E := le_max_left ..
    have hc := hg.grid.full ht (hg.weak E ht) hn hp hu (le_max_right ..) hf
    unfold E at hc
    rw [ite_eq_left hp]
    unfold weight;omega
  rw [ite_eq_right hp]
  exact (near_count _ hg hn hf rfl (by omega) (by omega) le_rfl (by omega)).trans
    (Nat.add_le_add_left (by decide) _)
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyWhole -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {Δ Ω : Finset K} {n z a b h e : ℕ}
def whole (d y m : ℕ) := if y = 2 then 14356*m+1024 else if d = 5 ∧ y = 3 then
  max (411600*m+1024) (14356*m+413200000001024) else 398470*m+1024
theorem fifth (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P = 3) (hu : jdeg P ≤ 5) (hl : Line.legal P) :
    Γ.card ≤ whole 5 3 (weight P) := by
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show 0 < degreeOf 1 P by omega)
  have hR := right_ne_zero_of_mul hn
  have hm := degree1 Q
  have hk := degree1 R
  rw [degreeOf_mul_eq hi.ne_zero hR] at hv
  rw [show jdeg (Q*R) = jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
  obtain ⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩ := split_solves hf
  rw [whole,ite_eq_right (by decide),ite_eq_left (by decide),weight_mul hi.ne_zero hR,mul_add,mul_add]
  by_cases hz : degreeOf 1 Q = 3
  · have hc := strong (hg.mono hΔ) hi h₁ (by unfold Small;omega)
      (show 14356 ≤ 411600 by decide) (by omega) (by omega)
    have hd := scalar (hg.mono hΩ) hR h₂ (by omega) (by omega) (show 14356 ≤ 411600 by decide)
    omega
  have hl₁ : ¬(jdeg Q ≤ 1 ∧ degreeOf 1 Q = 1) := fun he => hl Q (dvd_mul_right ..) he.1 he.2
  have hl₂ : ¬(jdeg R ≤ 1 ∧ degreeOf 1 R = 1) := fun he => hl R (dvd_mul_left ..) he.1 he.2
  have hc := near_pair (hg.mono hΔ) hi.ne_zero h₁ (by omega) (by omega)
  have hd := near_pair (hg.mono hΩ) hR h₂ (by omega) (by omega)
  -- The positive degrees add to three, so the large constant for a
  -- linear factor is charged only once.
  split at hc <;> split at hd <;> omega
theorem all_count (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P = y) (hu : jdeg P ≤ d) (hs : Small d y)
    (hl : d = 5 → y = 3 → Line.legal P) :
    Γ.card ≤ whole d y (weight P) := by
  unfold Small at hs
  by_cases hy : y = 2
  · rw [whole,ite_eq_left hy]
    exact near_count y hg hn hf hv (by omega) (by omega) le_rfl (by omega)
  by_cases hx : d = 5 ∧ y = 3
  · rw [hx.1,hx.2]
    exact fifth hg hn hf (by omega) (by omega) (hl hx.1 hx.2)
  rw [whole,ite_eq_right hy,ite_eq_right hx]
  exact near_count y hg hn hf hv (by omega) (by omega) (by decide) (by omega)

theorem whole_mono (d y : ℕ) {a b : ℕ} (h : a ≤ b) : whole d y a ≤ whole d y b := by
  unfold whole;split_ifs <;> omega
end Tiny
end Pressure
end Quartz72
end
end

/- QuartzTinyAngular -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Sheet
variable {P Q : Panel} {H : Law} {J : Switch}
variable {r : I → K} {g F f : Decoders} {t Γ Δ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E z d y n b e : ℕ}
theorem angular (line : LineLaw) (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hs : Small (jetDegree H) (degreeOf 1 H))
    (ha : degreeOf 2 H ≤ 11000) (hc : Counts g Γ H) :
    ∃ Q : Panel, Q ≠ 0 ∧ Solves (raw f) Γ Q ∧ degreeOf 1 Q = degreeOf 1 H ∧
      jdeg Q ≤ jetDegree H ∧ degreeOf 3 Q ≤ seedDegree H+10 ∧
      (jetDegree H = 5 → degreeOf 1 H = 3 → Line.legal Q) := by
  have hm : degreeOf 2 H < p := ha.trans_lt (by decide)
  obtain ⟨P,b,hb,h₀,h₁,h₂,h₃⟩ := clear_exists (pack H) (pack_degree2 H)
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hi.ne_zero) h₀.symm
  have hv := Line.lifted_slope hb h₀ hm hi.ne_zero h₂
  have hu := h₁.trans (pack_jdeg H)
  have hx : jdeg P+degreeOf 1 P ≤ 10 := by unfold Small at hs; omega
  have hr := ht.toBase.revBase
  let Q := J.rev.map2.lift 10 P
  have he : degreeOf 3 Q ≤ degreeOf 3 P+10 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,hr.lift_ne hp hx,?_,(exact_slope hr hp hx).trans hv,
    (hr.base_linear.jet _ _).trans hu,
    he.trans (Nat.add_le_add_right (h₃.trans (pack_degree3 H)) _),
    fun hl hv' => Line.no_line line hi hl hv' ha hb h₀ hr hp hx⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  apply (hr.fit_spec hh).zero hx
  apply RatFunc.algebraMap_injective L
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem field_data (ho : Output B V F g f w t)
    (h : Input r g t B V F a w) : FieldData (frame r B V F w) (raw f) t := by
  have ht := bank_transfer h ho
  refine ⟨?_,light ht h,fun _ hE => ht.weakPrices h hE⟩
  exact ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz => ho.degree h hz,
    fun _ hz => ho.hits h hz,ht.valuePrices h⟩
theorem direct (line : LineLaw) (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hs : Small (jetDegree H) (degreeOf 1 H))
    (ha : degreeOf 2 H ≤ 11000) (hb : 1 ≤ b) (he : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) :
    Γ.card ≤ whole (jetDegree H) (degreeOf 1 H) (2130706433*b+11010+2000000*degreeOf 1 H) := by
  obtain ⟨f,ho⟩ := output_exists h
  obtain ⟨Q,hq,hf,hv,hu,hd,hl⟩ := angular line (bank_transfer h ho) hΓ hi hs ha hc
  have hg := (field_data ho h).mono hΓ
  have hw := all_count hg hq hf hv hu hs hl
  refine hw.trans (whole_mono _ _ ?_)
  unfold seedDegree Soft.Twist.p at hd
  unfold weight
  omega
end Tiny
end Pressure
end Quartz72
end
end

/- IrisLineParts -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {i : Fin 4} {F : Law} {n : ℕ} {d : Fin 4 →₀ ℕ}
def parts (i : Fin 4) : Law →ₐ[XField] Polynomial Law :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem parts_free (hw : degreeOf i F = 0) : parts i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(parts i).toRingHom)
    (f₂:=(Polynomial.C : Law →+* Polynomial Law)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (parts i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change parts i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [parts,aeval_X,ite_eq_right h]
theorem parts_at (i : Fin 4) (F : Law) :
    (parts i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,parts,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem parts_mono (i : Fin 4) (d : Fin 4 →₀ ℕ) (c : XField) :
    parts i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,parts_free hw,map_pow,parts,aeval_X,ite_eq_left rfl]
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → Polynomial Law) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem parts_support (h : d ∈ ((parts i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem parts_clean (i : Fin 4) (F : Law) (n : ℕ) :
    degreeOf i ((parts i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := parts_support hd
  exact Finsupp.erase_same.le
theorem parts_degree (i : Fin 4) (F : Law) : (parts i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := parts_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
theorem parts_other (F : Law) (i e : Fin 4) (n : ℕ) :
    degreeOf e ((parts i F).coeff n) ≤ degreeOf e F := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨f,hf,_,rfl⟩ := parts_support hd
  by_cases h : e = i
  · rw [h,Finsupp.erase_same]; omega
  rw [Finsupp.erase_ne h]
  exact monomial_le_degreeOf e hf
variable {P : Law} {e : Fin 4 →₀ ℕ}
theorem parts_at_exp (i : Fin 4) (he : e ∈ P.support) :
    ((parts i P).coeff (e i)).coeff (e.erase i) = P.coeff e := by
  conv_lhs => rw [as_sum P,map_sum,slot_sum,coeff_sum]
  rw [sum_eq_single_of_mem e he]
  · rw [parts_mono,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl]
  intro t _ ht
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    intro hh
    apply ht
    ext j
    by_cases hj : j = i
    · subst j;exact h.symm
    simpa only [Finsupp.erase_ne hj] using DFunLike.congr_fun hh j
  rfl
theorem part_exists (i : Fin 4) (hn : P ≠ 0) :
    ((parts i P).coeff (degreeOf i P)) ≠ 0 := by
  obtain ⟨e,he,hw⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hn)
    (fun d => d i)
  rw [degreeOf_eq_sup,hw]
  intro h
  apply mem_support_iff.mp he
  rw [← parts_at_exp i he,h]
  rfl
theorem parts_degree_exact (i : Fin 4) (hn : P ≠ 0) :
    (parts i P).natDegree = degreeOf i P :=
  le_antisymm (parts_degree i P) (Polynomial.le_natDegree_of_ne_zero (part_exists i hn))
end Iris71.Line
end
end

/- IrisLineSlice -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
def specialize (a : XField) : Law →+* Law :=
  (Polynomial.evalRingHom (C a)).comp (parts 0).toRingHom
def atSite (H : Law) (a : XField) (n : ℕ) : Law :=
  specialize a ((parts 1 H).coeff n)
theorem spec_C (a b : XField) : specialize a (C b) = C b :=
  by rw [specialize,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,parts_free (degreeOf_C ..),Polynomial.coe_evalRingHom,Polynomial.eval_C]
theorem spec_X (a : XField) (j : Fin 4) :
    specialize a (MvPolynomial.X j) = if j = 0 then C a else MvPolynomial.X j := by
  by_cases h : j = 0 <;> simp [specialize,parts,h]
theorem spec_degree (a : XField) (i : Fin 4) (H : Law) :
    degreeOf i (specialize a H) ≤ if i = 0 then 0 else degreeOf i H := by
  change degreeOf i ((parts 0 H).eval _) ≤ _
  rw [Polynomial.eval_eq_sum_range]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun k _ =>
    (degreeOf_mul_le ..).trans ?_)
  rw [← map_pow,degreeOf_C,add_zero]
  split
  next h => subst i; exact (parts_clean ..).le
  exact parts_other ..
theorem site_free (H : Law) (a : XField) (n : ℕ) :
    degreeOf 0 (atSite H a n) = 0 ∧ degreeOf 1 (atSite H a n) = 0 := by
  unfold atSite
  exact ⟨Nat.eq_zero_of_le_zero (spec_degree _ 0 _),
    Nat.eq_zero_of_le_zero ((spec_degree _ 1 _).trans_eq (by simp [parts_clean]))⟩
theorem site_height (H : Law) (a : XField) (n : ℕ) :
    degreeOf 2 (atSite H a n) ≤ degreeOf 2 H :=
  (spec_degree a 2 _).trans (by rw [ite_eq_right (by decide)]; exact parts_other ..)
theorem somewhere {P : Polynomial Law} (hp : P ≠ 0) : ∃ a : XField, P.eval (C a) ≠ 0 := by
  by_contra! h
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  let _ : Infinite XField := Infinite.of_injective _ (RatFunc.algebraMap_injective K1_14.L)
  exact (Set.infinite_range_of_injective
    (C_injective _ _ : Function.Injective (C : XField →+* Law))).mono (by
      rintro _ ⟨a,rfl⟩;exact h a)
theorem two_sites (hn : H ≠ 0) (hy : degreeOf 1 H = 3) :
    ∃ a b : XField, b ≠ a ∧ atSite H a 3 ≠ 0 ∧ atSite H b 3 ≠ 0 := by
  let P := parts 0 ((parts 1 H).coeff 3)
  have hp : P ≠ 0 := by
    intro h
    apply part_exists 1 hn
    rw [hy,←parts_at 0 ((parts 1 H).coeff 3),show parts 0 _ = 0 from h,Polynomial.eval_zero]
  obtain ⟨a,ha⟩ := somewhere hp
  obtain ⟨b,hb⟩ := somewhere (mul_ne_zero hp (Polynomial.X_sub_C_ne_zero (C a)))
  rw [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hb
  exact ⟨a,b,fun h => sub_ne_zero.mp (right_ne_zero_of_mul hb) (congrArg C h),ha,
    left_ne_zero_of_mul hb⟩
end Iris71.Line
end
end

/- IrisLineStem -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
def rootAt (ρ : Law →+* T) (a : XField) (c d : T) := c * ρ (C a) + d
def lineMap (ρ : Law →+* T) (v w : T) : Law →+* T :=
  eval₂Hom (ρ.comp MvPolynomial.C)
    ![v,w,ρ (MvPolynomial.X 2),ρ (MvPolynomial.X 3)]
theorem specialize_eval (ρ : Law →+* T) (a : XField) (w : T) (H : Law) :
    (parts 1 H).eval₂ (ρ.comp (specialize a)) w = lineMap ρ (ρ (C a)) w H := by
  have he : (Polynomial.eval₂RingHom (ρ.comp (specialize a)) w).comp
      (parts 1).toRingHom = lineMap ρ (ρ (C a)) w := by
    ext i
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        parts_free (degreeOf_C ..),Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,spec_C,
        lineMap,eval₂Hom_C]
    fin_cases i <;> simp [lineMap,parts,spec_X]
  exact DFunLike.congr_fun he H
def stem (H : Law) (a : XField) (i j : Fin 3) : Law :=
  if i = 2 then -atSite H a j else if j.val = i.val+1 then atSite H a 3 else 0
theorem stem_eval (hy : degreeOf 1 H = 3)
    (h : ∀ u : T, lineMap ρ u (c*u+d) H = 0) (a : XField) (i : Fin 3) :
    (∑ j : Fin 3, ρ (stem H a i j) * (rootAt ρ a c d)^j.val) =
      ρ (atSite H a 3) * rootAt ρ a c d * (rootAt ρ a c d)^i.val := by
  have hh := h (ρ (C a))
  rw [← specialize_eval,Polynomial.eval₂_eq_sum_range' _ (n:=4)
    ((parts_degree 1 H).trans_lt (by omega))] at hh
  change (∑ j ∈ range 4, ρ (atSite H a j) * (rootAt ρ a c d)^j) = 0 at hh
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero] at hh
  fin_cases i <;> simp [Fin.sum_univ_three,stem]
  · ring
  · linear_combination -hh
end Iris71.Line
end
end

/- IrisLineMatrix -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
abbrev Pair := Fin 3 × Fin 3
def lead (H : Law) (a b : XField) :=
  (C b-C a) * atSite H a 3 * atSite H b 3
def side (H : Law) (a b : XField) (i j : Pair) : Law :=
  if j.2 = i.2 then (C b-MvPolynomial.X 0)*atSite H b 3*stem H a i.1 j.1 else 0
def traceAt (H : Law) (a b : XField) (i j : Pair) :=
  side H a b i j - side H b a i.swap j.swap
def block (H : Law) (a b : XField) : Matrix Pair Pair Law :=
  Matrix.of fun i j => (if j = i then lead H a b * MvPolynomial.X 1 else 0) - traceAt H a b i j
def pairVec (u v : T) (i : Pair) := u^i.1.val * v^i.2.val
theorem side_sum (ρ : Law →+* T) (u v : T) (H : Law) (a b : XField) (i : Pair) :
    ∑ j : Pair, ρ (side H a b i j) * pairVec u v j =
      (ρ (C b)-ρ (MvPolynomial.X 0))*ρ (atSite H b 3)*
      (∑ j : Fin 3, ρ (stem H a i.1 j)*u^j.val)*v^i.2.val := by
  rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  simp [side,pairVec,ite_mul,apply_ite]
  ring
theorem swap_sum (ρ : Law →+* T) (u v : T) (H : Law) (a b : XField) (i : Pair) :
    ∑ j : Pair, ρ (side H b a i.swap j.swap) * pairVec u v j =
    ∑ j : Pair, ρ (side H b a i.swap j) * pairVec v u j := by
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin 3) (Fin 3))
    (fun j : Pair => ρ (side H b a i.swap j) * pairVec v u j)]
  apply sum_congr rfl
  intro j _
  simp [pairVec,mul_comm]
theorem vanish (hy : degreeOf 1 H = 3) (a b : XField)
    (h : OnLine H ρ) : ρ (block H a b).det = 0 := by
  obtain ⟨c,d,he,h⟩ := h
  have hs (w : XField) := stem_eval (ρ:=ρ) (c:=c) (d:=d) hy h w
  let s := rootAt ρ a c d
  let t := rootAt ρ b c d
  rw [RingHom.map_det,← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨pairVec s t,fun h => ?_,?_⟩
  · have hh := congrFun h (0,0)
    simp [pairVec] at hh
  ext i
  simp only [Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,
    block,Matrix.of_apply,traceAt,map_sub,sub_mul,sum_sub_distrib,Pi.zero_apply]
  rw [swap_sum,side_sum,side_sum]
  have hb : (∑ j : Pair, ρ (if j = i then lead H a b * MvPolynomial.X 1 else 0)*pairVec s t j)
      = ρ (lead H a b * MvPolynomial.X 1)*pairVec s t i := by simp [ite_mul,apply_ite]
  rw [hb]
  change _ - (_ * (∑ j : Fin 3, ρ (stem H a i.1 j)*s^j.val)*_ -
     _ * (∑ j : Fin 3, ρ (stem H b i.swap.1 j)*t^j.val)*_) = 0
  rw [show (∑ j : Fin 3, ρ (stem H a i.1 j)*s^j.val) = ρ (atSite H a 3)*s*s^i.1.val
        from hs a i.1,
      show (∑ j : Fin 3, ρ (stem H b i.swap.1 j)*t^j.val) = ρ (atSite H b 3)*t*t^i.swap.1.val
        from hs b i.swap.1]
  simp only [lead,map_mul,map_sub,he,pairVec,s,t,rootAt,Prod.fst_swap,Prod.snd_swap]
  ring
end Iris71.Line
end
end

/- IrisLineDegree -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
variable {x y s x' y' s' : ℕ}
structure Cap (H : Law) (x y s : ℕ) : Prop where
  jet : jetDegree H ≤ x
  slope : degreeOf 1 H ≤ y
  tag : degreeOf 2 H ≤ s
theorem Cap.of_degrees (hx : degreeOf 0 H ≤ x) (hy : degreeOf 1 H ≤ y)
    (hs : degreeOf 2 H ≤ s) : Cap H (x+y) y s :=
  ⟨jetDegree_le fun d hd => Nat.add_le_add (degreeOf_le_iff.mp hx _ hd)
    (degreeOf_le_iff.mp hy _ hd),hy,hs⟩
theorem Cap.relax (h : Cap H x y s) (hx : x ≤ x') (hy : y ≤ y') (hs : s ≤ s') :
    Cap H x' y' s' := ⟨h.jet.trans hx,h.slope.trans hy,h.tag.trans hs⟩
theorem Cap.C (a : XField) : Cap (MvPolynomial.C a) 0 0 0 :=
  Cap.of_degrees (degreeOf_C ..).le (degreeOf_C ..).le (degreeOf_C ..).le
theorem Cap.zero (x y s : ℕ) : Cap 0 x y s := by
  rw [←map_zero (MvPolynomial.C : XField →+* Law)]
  exact (Cap.C _).relax (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
theorem Cap.sub (h : Cap H x y s) (g : Cap F x y s) : Cap (H-F) x y s := by
  refine ⟨jetDegree_le ?_,(degreeOf_sub_le ..).trans (max_le h.slope g.slope),
    (degreeOf_sub_le ..).trans (max_le h.tag g.tag)⟩
  intro d hd
  rcases mem_union.mp (support_sub _ _ _ hd) with hh|hh
  · exact (jet_index hh).trans h.jet
  exact (jet_index hh).trans g.jet
theorem Cap.mul (h : Cap H x y s) (g : Cap F x' y' s') :
    Cap (H*F) (x+x') (y+y') (s+s') :=
  ⟨(weightedTotalDegree_mul_le ..).trans (Nat.add_le_add h.jet g.jet),
   (degreeOf_mul_le ..).trans (Nat.add_le_add h.slope g.slope),
   (degreeOf_mul_le ..).trans (Nat.add_le_add h.tag g.tag)⟩
theorem Cap.sum {ι : Type} {t : Finset ι} {f : ι → Law}
    (h : ∀ i ∈ t, Cap (f i) x y s) : Cap (∑ i ∈ t, f i) x y s := by
  refine ⟨jetDegree_le ?_,(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi =>
    (h i hi).slope),(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi => (h i hi).tag)⟩
  intro d hd
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp (support_sum hd)
  exact (jet_index he).trans (h i hi).jet
theorem Cap.prod {ι : Type} (t : Finset ι) {f : ι → Law}
    (h : ∀ i, Cap (f i) x y s) :
    Cap (∏ i ∈ t, f i) (x*t.card) (y*t.card) (s*t.card) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,card_empty,Nat.mul_zero]
    simpa only [map_one] using Cap.C 1
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,card_insert_of_notMem hi,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,
      mul_comm]
    exact ih.mul (h i)
theorem site_cap (hh : degreeOf 2 H ≤ 11000) (a : XField) (n : ℕ) :
    Cap (atSite H a n) 0 0 11000 :=
  Cap.of_degrees (site_free ..).1.le (site_free ..).2.le ((site_height ..).trans hh)
theorem stem_cap (hh : degreeOf 2 H ≤ 11000) (a : XField) (i j : Fin 3) :
    Cap (stem H a i j) 0 0 11000 := by
  unfold stem
  split
  · rw [←zero_sub];exact (Cap.zero ..).sub (site_cap hh ..)
  split
  · exact site_cap hh ..
  exact Cap.zero ..
theorem lead_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) :
    Cap (lead H a b) 0 0 22000 :=
  (((Cap.C b).sub (Cap.C a)).mul (site_cap hh ..)).mul (site_cap hh ..)
theorem side_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) (i j : Pair) :
    Cap (side H a b i j) 1 0 22000 := by
  have hx : Cap (MvPolynomial.X 0) 1 0 0 :=
    Cap.of_degrees (degreeOf_X_self 0).le (degreeOf_X_of_ne (by decide)).le
      (degreeOf_X_of_ne (by decide)).le
  unfold side
  split
  · exact ((((Cap.C b).relax (by decide) le_rfl le_rfl).sub hx).mul
      (site_cap hh ..)).mul (stem_cap hh ..)
  exact Cap.zero ..
theorem trace_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) (i j : Pair) :
    Cap (traceAt H a b i j) 1 0 22000 :=
  (side_cap hh ..).sub (side_cap hh ..)
theorem block_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) (i j : Pair) :
    Cap (block H a b i j) 1 1 22000 := by
  have hy : Cap (MvPolynomial.X 1) 1 1 0 :=
    Cap.of_degrees (degreeOf_X_of_ne (by decide)).le (degreeOf_X_self 1).le
      (degreeOf_X_of_ne (by decide)).le
  rw [block,Matrix.of_apply]
  refine Cap.sub ?_ ((trace_cap hh ..).relax le_rfl (by decide) le_rfl)
  split
  · exact (lead_cap hh ..).mul hy
  exact Cap.zero ..
end Iris71.Line
end
end

/- IrisLineDet -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
variable {x y s x' y' s' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem integer_cap (z : ℤ) : Cap (z:Law) 0 0 0 := by
  simpa only [map_intCast] using Cap.C (z:XField)
theorem det_cap {M : Matrix ι ι Law} (h : ∀ i j, Cap (M i j) 1 1 22000) :
    Cap M.det (Fintype.card ι) (Fintype.card ι) (22000*Fintype.card ι) := by
  rw [Matrix.det_apply']
  apply Cap.sum
  intro σ _
  simpa only [card_univ,Nat.one_mul,Nat.zero_add] using
    (integer_cap (Equiv.Perm.sign σ)).mul
      (Cap.prod (f:=fun i => M (σ i) i) univ (fun i => h _ _))
theorem diagonal_degree {M : Matrix ι ι Law}
    (hd : ∀ i, degreeOf 1 (M i i) = 1) (hoff : ∀ i j, i ≠ j → degreeOf 1 (M i j) = 0) :
    degreeOf 1 M.det = Fintype.card ι := by
  have hne (i : ι) : M i i ≠ 0 := by
    intro h
    have := hd i
    rw [h,degreeOf_zero] at this
    contradiction
  have he : degreeOf 1 (∏ i, M i i) = Fintype.card ι := by
    rw [degreeOf_prod_eq _ _ (fun i _ => hne i)]
    simp [hd]
  let term (σ : Equiv.Perm ι) := ((Equiv.Perm.sign σ : ℤ) : Law) * ∏ i, M (σ i) i
  have h₁ : degreeOf 1 (term 1) = Fintype.card ι := by simpa [term] using he
  have hp (σ : Equiv.Perm ι) (hs : σ ≠ 1) :
      degreeOf 1 (term σ) < Fintype.card ι := by
    have hx := (integer_cap (Equiv.Perm.sign σ : ℤ)).slope
    unfold term
    apply (degreeOf_mul_le ..).trans_lt
    rw [Nat.eq_zero_of_le_zero hx,zero_add]
    refine (degreeOf_prod_le ..).trans_lt ?_
    have hh : ∑ i : ι, degreeOf 1 (M (σ i) i) < ∑ _ : ι, 1 := by
      apply sum_lt_sum
      · intro i _
        by_cases h : σ i = i
        · rw [h,hd]
        rw [hoff _ _ h];decide
      obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
        by_contra! hh
        exact hs (Equiv.ext hh)
      exact ⟨i,mem_univ _,by rw [hoff _ _ hi];decide⟩
    simpa using hh
  by_cases hn : Nonempty ι
  · have hpos : 0 < Fintype.card ι := Fintype.card_pos
    have ht : degreeOf 1 (∑ σ ∈ univ.erase (1:Equiv.Perm ι), term σ) < degreeOf 1 (term 1) := by
      rw [h₁]
      refine (degreeOf_sum_le ..).trans_lt (lt_of_le_of_lt ?_ (show Fintype.card ι-1 < Fintype.card ι by omega))
      exact Finset.sup_le fun σ hs => Nat.le_sub_one_of_lt (hp σ (mem_erase.mp hs).1)
    rw [Matrix.det_apply']
    change degreeOf 1 (∑ σ, term σ) = _
    rw [← add_sum_erase _ _ (mem_univ (1:Equiv.Perm ι)),degreeOf_add_eq_of_degreeOf_lt ht,h₁]
  let _ : IsEmpty ι := not_nonempty_iff.mp hn
  simp
theorem lead_ne (ha : atSite H a 3 ≠ 0) (hb : atSite H b 3 ≠ 0) (hab : b ≠ a) :
    lead H a b ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (fun h => hab (C_injective _ _ h))) ha) hb
theorem block_degree (hh : degreeOf 2 H ≤ 11000)
    (ha : atSite H a 3 ≠ 0) (hb : atSite H b 3 ≠ 0) (hab : b ≠ a) :
    degreeOf 1 (block H a b).det = 9 := by
  rw [show 9 = Fintype.card Pair by simp [Pair]]
  apply diagonal_degree
  · intro i
    rw [block,Matrix.of_apply,ite_eq_left rfl,sub_eq_add_neg]
    have hl : degreeOf 1 (lead H a b * MvPolynomial.X 1) = 1 := by
      rw [degreeOf_mul_eq (lead_ne ha hb hab) (X_ne_zero _),
        Nat.eq_zero_of_le_zero (lead_cap hh a b).slope,degreeOf_X_self]
    rw [degreeOf_add_eq_of_degreeOf_lt,hl]
    rw [degreeOf_neg,hl]
    exact (trace_cap hh ..).slope.trans_lt (by decide)
  intro i j h
  rw [block,Matrix.of_apply,ite_eq_right h.symm,zero_sub,degreeOf_neg]
  exact Nat.eq_zero_of_le_zero (trace_cap hh ..).slope
end Iris71.Line
end
end

/- IrisLineReady -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
theorem slope_le_jet (H : Law) : degreeOf 1 H ≤ jetDegree H :=
  degreeOf_le_iff.mpr fun e he => (Nat.le_add_left _ _).trans (jet_index he)
theorem exceeds (hx : jetDegree H = 5) (hy : degreeOf 1 H = 3)
    (ht : jetDegree F ≤ 9) (hu : degreeOf 1 F = 9) : ¬ H ∣ F := by
  have hn : F ≠ 0 := by rintro rfl; simp at hu
  rintro ⟨Q,rfl⟩
  have hh := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  have he : jetDegree (H*Q) = jetDegree H + jetDegree Q :=
    weightedTotalDegree_mul _ H Q hh hq
  rw [degreeOf_mul_eq hh hq] at hu
  have hs := slope_le_jet Q
  omega
theorem line_law : Quartz72.LineLaw := by
  intro H hi hx hy hh
  obtain ⟨a,b,hab,ha,hb⟩ := two_sites hi.ne_zero hy
  have hc := det_cap (block_cap hh a b)
  rw [show Fintype.card Pair = 9 by simp [Pair]] at hc
  have hd := block_degree hh ha hb hab
  refine ⟨_,exceeds hx hy hc.jet hd,hd.trans_le (by decide),hc.tag.trans (by decide),?_⟩
  intro T _ ρ h
  exact vanish hy a b h
end Iris71.Line
end
end

end
end AgMerge_RibbonTiny

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Iris71.Geo.Radial.Sea
class Mode where
  start : ℕ
  shift : ℕ
  tip : ℕ
  low : 910 ≤ start
  long : 40000 ≤ tip
  small : shift ≤ 50
variable [band : Mode]
def principal (l : ℕ) := 779906530890254092*l-229693525410967210108
def opening := band.start+band.shift
def baseCost := opening*15246162770275635472368
noncomputable def density (_h a b : ℕ) : ℚ :=
  ((principal opening:ℚ) - (baseCost:ℚ)*(1/a+1/b))/(band.start*88021*15356474362984:ℚ)
end Iris71.Geo.Radial.Sea


set_option autoImplicit false
set_option linter.unusedSectionVars false
/- IrisRadialEnvelope -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit


def Site (g : Decoders) (w : K) (t : Finset K) (h : ℕ) : Prop :=
  Packet72 g w t (h+band.shift) ∧ 970 ≤ h+band.shift ∧ h+band.shift ≤ 5460 ∧
    band.start ≤ h ∧ 2*(h+band.shift) ≤ 3*h ∧
    Atlas71.Lift.HasMixedLift g w t (h+band.shift) (band.tip+h) (3*h)
def liftSpace (g : Decoders) (w : K) (t : Finset K) (h A B i : ℕ) : System :=
  Atlas71.Physical.Mixed.bundle g w t A B 88021 28892 (band.tip+h) (3*h) (3*h) i
def rayRadius (h d m : ℕ) : ℚ := (9950+band.shift+h)*d / ((129/1000)*p7000*m:ℚ)
def WideValue : Prop :=
  ∀ {g : Decoders} {w : K} {t Γ : Finset K} {h d e m : ℕ}
    {f : MvPolynomial (Fin 2) Ω},
  Site g w t h → 910 ≤ h → h ≤ 5460 → Γ ⊆ t →
  0 < m → rayRadius h d m < 1 → f ≠ 0 → degreeOf 0 f ≤ e → degreeOf 1 f ≤ d →
  (∀ z ∈ Γ, f ∈ thick ![point g w z 3,point g w z 0] m) →
  (Γ.card:ℚ)*m^2 ≤ cost (rayRadius h d m)*d*e + (e+(d:ℚ))*m
structure Tangent where
  μ : ℚ
  α : ℚ
  β : ℚ
  L : ℚ
  c : ℚ
  t : ℚ
  e : ℚ
structure Fits (r : Tangent) (q : Tray) (h : ℕ) : Prop where
  a : 0 < q.a
  b : 0 < q.b
  A : 0 < q.A
  B : 0 < q.B
  first : q.a*(q.y*q.A+28892+(2*q.y-1)*14446) < p7000
  second : q.b*q.B < p7000
  Lpos : 0 < r.L
  Lbound : (9950+band.shift+h:ℚ) ≤ r.L*((129/1000)*p7000)
  ebound : (band.tip+h:ℚ) ≤ r.e*(3*h)
  α : 0 ≤ r.α
  β : 0 < r.β
  c : 0 ≤ r.c
  t : 0 ≤ r.t
  leading : 1 ≤ r.μ*r.β
  square : r.c-2*(r.μ*r.β-1)*r.t ≤ (r.μ*r.L-1/(p7000:ℚ))*r.β+r.α-8001/1000
  linear : (r.μ*r.β-1)*r.t^2-2*r.c*r.t ≤ 8001/1000*r.α-4*r.L
  base : r.c*r.t^2 ≤ 4*r.L*r.α
  disc : 89 ≤ 40*(r.μ*r.β-1)*(r.α+r.L)
  pole : r.β/p7000 ≤ r.α+r.L
def envelope (r : Tangent) (q : Tray) (i j τ : ℕ) : ℚ :=
  let x : ℚ := q.x
  let y : ℚ := q.y
  let k := (τ:ℚ)-j
  let d := y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*k
  let v := y*q.B+28892+1-2*y*i-2*j+(2*y-1)*k
  i+(j:ℚ)+r.e*((r.L+r.α)*d+r.β*v)
def OrderPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h n i A B d : ℕ}
    {P : Ideal R} {F Q : R} {G : Root F} {H : Raw} {r : Tangent},
    Site g s t h → 910 ≤ h → h ≤ 5460 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    Fits r (tray F A B) h →
    (∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z)) →
    r.μ*p7000*planeB F < (Γ.card:ℚ) →
    Q ∈ successive (liftSpace g s t h (planeA F*A) (planeB F*B) n) F i →
    ¬F ∣ Q → (n+1:ℚ) ≤ (3*h:ℚ)*envelope r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree)
def BadPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h d : ℕ}
    {P : Ideal R} {F : R} {G : Root F} {H : Raw} {L : ℚ},
    Site g s t h → 910 ≤ h → h ≤ 5460 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    TwoLight P → On g s P Γ → (∀ z ∈ Γ, ¬Regular F (jetH H) (botH H) (point g s z)) →
    6*planeY F*planeA F < p7000 → (9950+band.shift+h:ℚ) ≤ L*((129/1000)*p7000) →
    L*badDegree (planeX F) (planeY F) < 1 →
    let m : ℚ := badDegree (planeX F) (planeY F)
    let k : ℚ := badHeight (planeY F) (planeA F) (planeB F)
    (Γ.card:ℚ) ≤ (cost (L*m)*m+1)*k + m
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayCubic71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
variable {x y v : ℚ}
theorem Fits.flat_bound (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*x-y/p7000)*x ≤ (89/10*y+x)*v) :
    x ≤ (r.L+r.α)*y+r.β*v := by
  have ha := add_pos_of_pos_of_nonneg p.Lpos p.α
  have hd : 89/10 ≤ 4*(r.μ*r.β-1)*(r.L+r.α) := by
    linarith only [p.disc]
  have hb : 89/10*x*y ≤ (r.μ*r.β-1)*x^2 + 89/10*(r.L+r.α)*y^2 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
  have hq := mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
  have he' := mul_le_mul_of_nonneg_right he p.β.le
  apply le_of_mul_le_mul_left _ (show 0 < 89/10*y+x by positivity)
  simp only [div_eq_mul_inv] at hq he' hb ⊢
  linarith only [hb,hq,he']
theorem Fits.flat_balanced (p : Fits r q h)
    (hp : 10000001 ≤ 4000000*(r.μ*r.β-1)*(r.α+r.L)) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*x-y/p7000)*x ≤ (10000001/1000000*y+x)*v) :
    x ≤ (r.L+r.α)*y+r.β*v := by
  have ha := add_pos_of_pos_of_nonneg p.Lpos p.α
  have hd : 10000001/1000000 ≤ 4*(r.μ*r.β-1)*(r.L+r.α) := by
    linarith only [hp]
  have hb : 10000001/1000000*x*y ≤ (r.μ*r.β-1)*x^2 + 10000001/1000000*(r.L+r.α)*y^2 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
  have hq := mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
  have he' := mul_le_mul_of_nonneg_right he p.β.le
  apply le_of_mul_le_mul_left _ (show 0 < 10000001/1000000*y+x by positivity)
  simp only [div_eq_mul_inv] at hq he' hb ⊢
  linarith only [hb,hq,he']
theorem Fits.cubic (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x) :
    0 ≤ (r.μ*(x+r.L*y)-y/p7000)*x^2*r.β -
      ((8001/1000*x+4*r.L*y)*y+x^2)*(x-r.α*y) := by
  have ha : 0 ≤ ((r.μ*r.β-1)*x + r.c*y)*(x-r.t*y)^2 :=
    mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr p.leading) hx.le)
      (mul_nonneg p.c hy)) (sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_right p.square (show 0 ≤ y*x^2 by positivity)
  have hc := mul_le_mul_of_nonneg_right p.linear (show 0 ≤ y^2*x by positivity)
  have hd := mul_le_mul_of_nonneg_right p.base (show 0 ≤ y^3 by positivity)
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [ha,hb,hc,hd]
theorem Fits.ceiling (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*(x+r.L*y)-y/p7000)*x^2 ≤ ((8001/1000*x+4*r.L*y)*y+x^2)*v) :
    x ≤ r.α*y + r.β*v := by
  have hu : 0 < (8001/1000*x+4*r.L*y)*y+x^2 := by have := p.Lpos; positivity
  apply le_of_mul_le_mul_left _ hu
  linarith only [p.cubic hy hx,mul_le_mul_of_nonneg_right he p.β.le]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayBad71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem radius_cap {u : ℚ} (hp : 0 < m)
    (hu : (9950+band.shift+h:ℚ) ≤ u*((129/1000)*p7000)) :
    rayRadius h d m ≤ u*d/m := by
  have h₀ : 0 < (129/1000:ℚ)*p7000 := by unfold p7000;norm_num
  have h₁ : 0 < (m:ℚ) := by positivity
  rw [rayRadius,div_le_div_iff₀ (mul_pos h₀ h₁) h₁]
  linarith only [mul_le_mul_of_nonneg_right hu
    (show 0 ≤ (d:ℚ)*m by positivity)]
theorem bad_price (v : WideValue) : BadPrice := by
  intro g s t Γ h d P F G H u pk hl hh hs p ig l ht on₀ nz ha hu hm
  obtain ⟨f,hf,he,hd,hz⟩ := exception_bound p ig ht l ha
  have hr : rayRadius h (badDegree (planeX F) (planeY F)) 1 ≤
      u * badDegree (planeX F) (planeY F) := by
    simpa using radius_cap (d:=badDegree (planeX F) (planeY F)) (m:=1) (by decide) hu
  have hc := v pk hl hh hs (by decide : 0 < 1) (hr.trans_lt hm) hf he hd
    (fun z he => hz _ (seeds_eq g s z) (on₀ z he F p.mem) (on₀ z he (jetH H) ig.graph.law) (nz z he))
  simp only [Nat.cast_one,one_pow,mul_one] at hc
  dsimp only
  have hk := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hm)
      (Nat.cast_nonneg (α:=ℚ) (badDegree (planeX F) (planeY F))))
    (Nat.cast_nonneg (α:=ℚ) (badHeight (planeY F) (planeA F) (planeB F)))
  linarith only [hc,hk]
end Iris71.Geo.Radial.Sea
end
end


set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def SupplyPrice7101 : Prop :=
  ∀ {g : Decoders} {w : K} {t : Finset K} {h A B : ℕ},
  Site g w t h → 910 ≤ h → h ≤ 5460 → 0 < A → A < p7000 → 0 < B → B < p7000 →
  density h A B * (h*88021) * (A*B*15356474362984) ≤
   ∑ i ∈ Finset.range (Atlas71.Physical.Mixed.altitude 64485 88021 28892 (h+band.shift)), (Module.finrank Ω (liftSpace g w t h A B i) : ℚ)
end Iris71.Geo.Radial.Sea
end
/- AtlasRayScale71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
variable {M C v μ D E b l x : ℚ}
theorem cost_scale (hM : 0 < M) (hx : 0 < x) (he : M = x + l*D) :
    (4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*x^2 = (8001/1000*x+4*l*D)*M := by
  have h : 1-l*D/M = x/M := by
    field_simp
    linarith
  rw [h]
  field_simp
  linarith only [he]
theorem adjust (hd : 0 ≤ D) (hb : 1 ≤ b) (hM : 0 < M) (he : E ≤ p7000*b*v)
    (ht : μ*p7000*b*M^2 ≤ C*D*E+(E+D)*M) (hc : 0 ≤ C) :
    (μ*M-D/p7000)*M ≤ (C*D+M)*v := by
  have hp : (0:ℚ) < p7000 := by unfold p7000;norm_num
  have hp' : 0 < (p7000:ℚ)*b := mul_pos hp (by linarith)
  have hv : C*D*E+(E+D)*M ≤ C*D*(p7000*b*v)+(p7000*b*v+D*b)*M :=
    add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hc hd))
      (mul_le_mul_of_nonneg_right (add_le_add he (le_mul_of_one_le_right hd hb)) hM.le)
  apply le_of_mul_le_mul_left _ hp'
  have hq : (p7000:ℚ)*(D/p7000) = D := by field_simp
  calc
    _ = μ*p7000*b*M^2 - (p7000:ℚ)*(D/p7000)*b*M := by ring
    _ ≤ C*D*(p7000*b*v)+(p7000*b*v+D*b)*M - D*b*M := by
      rw [hq]
      exact sub_le_sub (ht.trans hv) le_rfl
    _ = _ := by ring
theorem unscale (hM : 0 < M) (hx : 0 < x) (he : M = x + l*D)
    (ht : (μ*M-D/p7000)*M ≤ ((4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*D+M)*v) :
    (μ*(x+l*D)-D/p7000)*x^2 ≤ ((8001/1000*x+4*l*D)*D+x^2)*v := by
  apply le_of_mul_le_mul_right _ hM
  rw [← he]
  have hh := cost_scale hM hx he
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg x),
    congrArg (fun z : ℚ => z*D*v) hh]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayLimit71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
variable {f : MvPolynomial (Fin 2) Ω} {E b : ℕ} {v : ℚ}
theorem Fits.measure (p : Fits r q h) (v₀ : WideValue)
    (pk : Site g s t h) (hl : 910 ≤ h) (hh : h ≤ 5460) (hs : Γ ⊆ t)
    (hp : 0 < m) (hf : f ≠ 0) (he : degreeOf 0 f ≤ E) (hd : degreeOf 1 f ≤ d)
    (hc : ∀ z ∈ Γ, f ∈ thick ![point g s z 3,point g s z 0] m)
    (hb : 0 < b) (ht : r.μ*p7000*b < (Γ.card:ℚ)) (hk : (E:ℚ) ≤ p7000*b*v) :
    (m:ℚ) ≤ (r.L+r.α)*d+r.β*v := by
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg E) hk)
    (by have h₁ : 0 < (p7000:ℚ) := by norm_num [p7000]
        positivity)
  have hm : (0:ℚ) < m := by positivity
  by_cases ha : (m:ℚ) ≤ r.L*d
  · linarith only [ha,mul_nonneg p.α (Nat.cast_nonneg (α:=ℚ) d),mul_nonneg p.β.le hv]
  have hx : 0 < (m:ℚ)-r.L*d := sub_pos.mpr (lt_of_not_ge ha)
  have hu : r.L*d/m < 1 := (div_lt_one hm).mpr (lt_of_not_ge ha)
  have hOld := p.Lbound
  have hr := radius_cap (d:=d) hp hOld
  have hz := v₀ pk hl hh hs hp (hr.trans_lt hu) hf he hd hc
  have h₀ := mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hu) (Nat.cast_nonneg (α:=ℚ) d))
    (Nat.cast_nonneg (α:=ℚ) E)
  have h₂ := (h₀.trans hz).trans (add_le_add h₁ le_rfl)
  have h₃ := adjust (Nat.cast_nonneg d) hb' hm hk h₂ (cost_pos hu).le
  rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (89/10:ℚ) with hflat|hcurve
  · rw [cost,max_eq_left hflat] at h₃
    have h₄ := p.flat_bound (Nat.cast_nonneg d) hm h₃
    linarith only [h₄]
  rw [cost,max_eq_right hcurve] at h₃
  have h₄ := unscale hm hx (by ring) h₃
  have h₅ := p.ceiling (Nat.cast_nonneg d) hx h₄
  linarith only [h₅]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayLayer71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem Fits.layers_le (u : Fits r q h) :
    liftSpace g s t h (q.a*q.A) (q.b*q.B) n ≤ bin q 0 0 := by
  intro Q hQ
  have hu := mixedSections_le _ _ _ _ _ _ _ hQ
  rw [boxSpace,mem_restrictSupport_iff] at hu
  apply mem_bin.mpr
  intro e he
  obtain ⟨hd,hw,hs⟩ := hu he
  change e 0+e 1+e 2 ≤ 88021 at hd
  change e 1+2*e 2 ≤ 28892 at hw
  have ha : e 3 ≤ q.a*q.A-1 := hs 0
  have hb : e 4 ≤ q.b*q.B-1 := hs 1
  have hp := Nat.mul_pos u.a u.A
  have hp' := Nat.mul_pos u.b u.B
  simp only [allowed,mul_zero,add_zero]
  omega
structure LayerCaps (q : Tray) (i j d w A B τ : ℕ) : Prop where
  rank_le : j ≤ τ
  degree_le : τ ≤ w/2
  pos : 0 < q.y
  le : q.y ≤ q.x
  jd : j ≤ d
  jw : 2*j ≤ w
  total : d + q.x*i = 88021
  index : w + q.y*i = 28892
  left : A + q.a*i < q.a*q.A
  right : B + q.b*i < q.b*q.B
variable {A₀ B₀ : ℕ}
theorem Law.sizes (l : Law F J N D G) (hn : ¬F ∣ Q)
    (hj : (vertical F Q).rootMultiplicity G = j) (hq : Q ∈ bin (tray F A₀ B₀) i 0) :
    ∃ d w A B, LayerCaps (tray F A₀ B₀) i j d w A B (vertical F Q).natDegree ∧ Dims Q d w A B := by
  have hn' : Q ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  let q := tray F A₀ B₀
  have hd := mem_bin.mp hq
  obtain ⟨e,he⟩ := support_nonempty.mpr hn'
  have hu : allowed q i 0 e := hd e he
  unfold allowed at hu
  let d := 88021-q.x*i
  let w := 28892-q.y*i
  let A := q.a*q.A-q.a*i-1
  let B := q.b*q.B-q.b*i-1
  have hD : Dims Q d w A B := by
    intro a ha
    have h₀ : allowed q i 0 a := hd a ha
    unfold allowed at h₀
    unfold d w A B
    omega
  have hj' : j ≤ degreeOf 2 Q := hj ▸ l.root_le hn
  have h₂ : degreeOf 2 Q ≤ d := degreeOf_le_iff.mpr fun a ha => by
    have := (hD a ha).1
    omega
  have h₃ : degreeOf 2 Q ≤ w/2 := hD.bound
  refine ⟨d,w,A,B,?_,hD⟩
  change LayerCaps q i j d w A B (vertical F Q).natDegree
  have hs : j ≤ (vertical F Q).natDegree := hj ▸ l.root_degree hn
  have hc : (vertical F Q).natDegree ≤ degreeOf 2 Q :=
    Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)
  refine ⟨hs,hc.trans h₃,l.balance.positive,l.balance.ordered,by omega,by omega,?_,?_,?_,?_⟩ <;>
    dsimp only [d,w,A,B] <;> omega
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayCaps71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
def boundK (q : Tray) (i j τ : ℕ) : ℚ :=
  (τ:ℚ) - j
def boundX (q : Tray) (i j τ : ℕ) : ℚ :=
  let x : ℚ := q.x
  let y : ℚ := q.y
  y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*boundK q i j τ
def boundV (q : Tray) (i j τ : ℕ) : ℚ :=
  let y : ℚ := q.y
  y*q.B+28892+1-2*y*i-2*j+(2*y-1)*boundK q i j τ
def sizesAt (q : Tray) (d w A B j τ : ℕ) : Fin 3 → ℕ :=
  verticalLimits q.x q.y q.a q.b d w A B j τ
theorem LayerCaps.k (a : LayerCaps q i j d w A B τ) :
    ((τ-j:ℕ):ℚ) ≤ boundK q i j τ := by
  rw [boundK,Nat.cast_sub a.rank_le]
theorem LayerCaps.first_bound (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    sizesAt q d w A B j τ 1 < p7000 := by
  have hw : w ≤ 28892 := by have := a.index;omega
  have hs : (τ-j) ≤ 14446 := by have := a.degree_le;omega
  have ht : A ≤ q.a*q.A := by have := a.left;omega
  have hy : 1 ≤ q.y := a.pos
  change q.y*(A+q.a*(τ-j))+q.a*(w-2*j+(q.y-1)*(τ-j)) < p7000
  refine lt_of_le_of_lt ?_ p.first
  calc
    _ ≤ q.y*(q.a*q.A+q.a*14446)+q.a*(28892+(q.y-1)*14446) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ht (Nat.mul_le_mul_left _ hs)))
        (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hs)))
    _ = _ := by
      rw [show 2*q.y-1=q.y+(q.y-1) by omega]
      ring
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayWidth71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem LayerCaps.width (a : LayerCaps q i j d w A B τ) :
    (sizesAt q d w A B j τ 0:ℚ) ≤ boundX q i j τ := by
  have ht : (d:ℚ)+q.x*i = 88021 := by exact_mod_cast a.total
  have hw : (w:ℚ)+q.y*i = 28892 := by exact_mod_cast a.index
  have hx : 1 ≤ q.x := a.pos.trans_le a.le
  have hy : 1 ≤ q.y := a.pos
  have h₀ : 0 ≤ (q.x:ℚ)-q.y := sub_nonneg.mpr (by exact_mod_cast a.le)
  have h₁ : 0 ≤ (q.x:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hx)
  have h₂ : 0 ≤ (q.y:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hy)
  have h₃ : 0 ≤ (2:ℚ)*q.x*q.y-(q.y:ℚ)^2-q.x := by
    linarith only [mul_nonneg h₀ h₂,mul_nonneg (Nat.cast_nonneg (α:=ℚ) q.y) h₁]
  change ((q.y*(d-j+(q.x-1)*(τ-j))+(q.x-q.y)*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ) ≤ _
  dsimp only [boundX]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub a.jd,Nat.cast_sub hx,Nat.cast_sub a.le,Nat.cast_sub a.jw,Nat.cast_sub hy]
  have he := mul_le_mul_of_nonneg_left a.k h₃
  linarith only [he,congrArg (fun z : ℚ => q.y*z) ht,congrArg (fun z : ℚ => ((q.x:ℚ)-q.y)*z) hw]
theorem LayerCaps.height (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    (sizesAt q d w A B j τ 2:ℚ)+1 ≤ q.b*boundV q i j τ := by
  have hw : (w:ℚ)+q.y*i = 28892 := by exact_mod_cast a.index
  have hB : (B:ℚ)+q.b*i ≤ q.b*q.B := by exact_mod_cast a.right.le
  have hy : 1 ≤ q.y := a.pos
  have h₁ : 1 ≤ (q.b:ℚ) := by exact_mod_cast p.b
  have h₂ : 1 ≤ (q.y:ℚ) := by exact_mod_cast hy
  have h₃ : 0 ≤ (q.b:ℚ)*(2*q.y-1) := mul_nonneg (by positivity) (by linarith)
  change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1 ≤ _
  dsimp only [boundV]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub a.jw,Nat.cast_sub hy]
  have he := mul_le_mul_of_nonneg_left a.k h₃
  linarith only [he,h₁,congrArg (fun z : ℚ => q.b*z) hw,
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg q.y)]
theorem LayerCaps.combined (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    ((sizesAt q d w A B j τ 1 + p7000*sizesAt q d w A B j τ 2:ℕ):ℚ) ≤ p7000*q.b*boundV q i j τ := by
  have hp : 0 < (p7000:ℚ) := by norm_num [p7000]
  have ht : (sizesAt q d w A B j τ 1:ℚ) ≤ p7000 := by exact_mod_cast (a.first_bound p).le
  rw [Nat.cast_add,Nat.cast_mul]
  linarith only [ht,mul_le_mul_of_nonneg_left (a.height p) hp.le]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayMean71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem cover_steps (h n i j : ℕ) :
    ∃ m : ℕ, n+1 ≤ 3*h*(i+j)+(band.tip+h)*m ∧
      (0 < m → 3*h*(i+j)+(band.tip+h)*(m-1) < n+1) := by
  have ex : ∃ m : ℕ, n+1 ≤ 3*h*(i+j)+(band.tip+h)*m := by
    exact ⟨n+1,le_trans (Nat.le_mul_of_pos_left _ (show 0 < band.tip+h by have := band.long; omega))
      (Nat.le_add_left ..)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  intro h₀
  exact lt_of_not_ge (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega))
theorem LayerCaps.vpos (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    0 ≤ boundV q i j τ := by
  have hp : 0 < (q.b:ℚ) := by exact_mod_cast p.b
  exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height p)) hp
theorem LayerCaps.finish (a : LayerCaps q i j d w A B τ) (p : Fits r q h)
    (hc : n+1 ≤ 3*h*(i+j)+(band.tip+h)*m)
    (hm : 0 < m → (m:ℚ) ≤ (r.L+r.α)*sizesAt q d w A B j τ 0 + r.β*boundV q i j τ) :
    (n+1:ℚ) ≤ (3*h:ℚ)*envelope r q i j τ := by
  have h₀ : (n+1:ℚ) ≤ (3*h:ℚ)*(i+j)+(band.tip+h:ℚ)*m := by exact_mod_cast hc
  have hp := a.vpos p
  have hs : 0 ≤ r.L+r.α := add_nonneg p.Lpos.le p.α
  have h₁ : (m:ℚ) ≤ (r.L+r.α)*boundX q i j τ+r.β*boundV q i j τ := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
    rcases Nat.eq_zero_or_pos m with h|h
    · rw [h,Nat.cast_zero]
      exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
    exact hm h
  have h₂ := mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ r.e*(3*h) by exact (le_trans (by positivity) p.ebound))
  change (n+1:ℚ) ≤ (3*h:ℚ)*(i+(j:ℚ)+r.e*((r.L+r.α)*boundX q i j τ+r.β*boundV q i j τ))
  linarith only [h₀,h₂,h₃]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayOrder71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem order_price (v : WideValue) : OrderPrice := by
  intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn
  let j := (vertical F Q).rootMultiplicity G
  obtain ⟨d',w,A',B',c,hD⟩ := Law.sizes l hn (show (vertical F Q).rootMultiplicity G = j from rfl)
    (success_le p u.layers_le i hq)
  obtain ⟨m,hm,hstep⟩ := cover_steps h n i j
  apply LayerCaps.finish c u hm
  intro hpos
  have hw : w/2 < p7000 := by have := c.index;unfold p7000;omega
  obtain ⟨f,hf,hb,hV⟩ := l.vertical_sweep hD hn hw (show (vertical F Q).rootMultiplicity G = j from rfl)
    (show 3*h ≤ band.tip+h by have := band.long; omega) (hstep hpos)
  have h₀ : ∀ k, degreeOf k f ≤ sizesAt (tray F A B) d' w A' B' j (vertical F Q).natDegree k := hb
  obtain ⟨hc,he,hd⟩ := collapse_bounds hf ((h₀ 1).trans_lt (c.first_bound u))
  refine u.measure v pk hl hh hs hpos hc
    (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
    (hd.trans (h₀ 0)) ?_ u.b ht (c.combined u)
  intro z he'
  apply collapse_order (seeds_eq g s z)
  apply hV _ (hz z he')
  change F^i*Q ∈ liftSpace g s t h (planeA F*A) (planeB F*B) n at hq
  exact hq.2 _ ⟨z,hs he',rfl⟩
end Iris71.Geo.Radial.Sea
end
end




set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
variable [band : Sea.Mode]
def smallCost (lo x y b : ℕ) : ℕ :=
  Quartz72.Pressure.Tiny.whole x y
    (2130706433*(min b (if lo = 1468 then 120 else 2000))+11010+2000000*y)

theorem small_mono {b B : ℕ} (lo x y : ℕ) (hb : b ≤ B) :
    smallCost lo x y b ≤ smallCost lo x y B := by
  apply Quartz72.Pressure.Tiny.whole_mono
  split <;> omega

def Ticket.validSea (r : Ticket) (lo hi : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K}
    {t Γ : Finset K} {h : ℕ} {N : ℚ},
    Sea.Site g s t h → lo ≤ h → h ≤ hi → Γ ⊆ t → On g s P Γ →
    PlaneLaw P F 1 → InGraph P F H → TwoLight P →
    planeX F = r.x → planeY F = r.y →
    r.al ≤ planeA F → planeA F ≤ r.ah → r.bl ≤ planeB F → planeB F ≤ r.bh →
    0 ≤ N → N ≤ 251 → N*Census.scale ≤ Γ.card →
    (planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100)) →
    (3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost lo (planeX F) (planeY F) (planeB F)) →
    N ≤ val r.rate
def Book.validSea (b : Book) (lo hi : ℕ) : Prop := ∀ i < b.size, (b.row i).validSea lo hi
end Radial
end Iris71.Geo
/- IrisAxisCue -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
structure Cue where
  A : ℕ
  B : ℕ
  μ : ℕ
  α : ℕ
  β : ℕ
  c : ℕ
  t : ℕ
  step : ℕ
  num : ℕ
  alt : Bool := false
def scale12 : ℕ := 1000000000000
def capL (hi : ℕ) := (9950+band.shift+hi)*1000*scale12/(129*p7000)+1
def Cue.slope (_u : Cue) (hi : ℕ) := capL hi
def capE (lo : ℕ) := (band.tip+lo)*scale12/(3*lo)+1
def Cue.tangent (u : Cue) (lo hi : ℕ) : Tangent :=
  ⟨u.μ,rat scale12 u.α,rat scale12 u.β,rat scale12 (u.slope hi),
    rat scale12 u.c,rat scale12 u.t,rat scale12 (capE lo)⟩
def Cue.box (u : Cue) (r : Ticket) (a b : ℕ) : Tray := ⟨r.x,r.y,a,b,u.A,u.B⟩
def Cue.basic (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  decide (910 ≤ lo ∧ hi ≤ 5460 ∧ 0 < r.y ∧ r.y ≤ r.x ∧ 0 < r.al ∧ 0 < r.bl ∧
    0 < u.A ∧ 0 < u.B ∧ 0 < u.β ∧ 6*r.y*r.ah < p7000 ∧
    r.ah * (r.y*u.A+28892+(2*r.y-1)*14446) < p7000 ∧ r.bh*u.B < p7000)
def Cue.cubic (u : Cue) (hi : ℕ) : Bool :=
  let lead := u.μ*u.β-scale12
  decide (scale12 ≤ u.μ*u.β ∧
    1000*(u.c*p7000*scale12+u.β*scale12)+8001*p7000*scale12^2 ≤
      1000*(2*lead*u.t*p7000+u.μ*(u.slope hi)*u.β*p7000+u.α*scale12*p7000) ∧
    1000*(lead*u.t^2+4*(u.slope hi)*scale12^2) ≤ 8001*u.α*scale12^2+2000*u.c*u.t*scale12 ∧
    u.c*u.t^2 ≤ 4*(u.slope hi)*u.α*scale12 ∧
    89*scale12^2 ≤ 40*lead*(u.α+u.slope hi) ∧
    u.β ≤ p7000*(u.α+u.slope hi))
def Cue.fees (u : Cue) (r : Ticket) (hi : ℕ) : Bool :=
  let d := badDegree r.x r.y
  let k := badHeight r.y r.ah r.bh
  let v := scale12-(capL hi)*d
  decide ((capL hi)*d < scale12 ∧
    ((4*scale12^2+5*scale12*v)*d+v^2)*k + (d+u.μ*p7000*r.bh)*v^2
      ≤ r.rate*10000000*v^2)
def Cue.pre (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  u.basic r lo hi && u.cubic hi && u.fees r hi
def Covered (r : Ticket) (a b : ℕ) : Prop := r.al ≤ a ∧ a ≤ r.ah ∧ r.bl ≤ b ∧ b ≤ r.bh
def Coherent (u : Cue) (r : Ticket) (lo hi : ℕ) : Prop :=
  910 ≤ lo ∧ hi ≤ 5460 ∧ 0 < r.y ∧ r.y ≤ r.x ∧ 0 < r.al ∧ 0 < r.bl ∧ 0 < u.A ∧ 0 < u.B ∧
  ∀ a b h, Covered r a b → lo ≤ h → h ≤ hi →
    Fits (u.tangent lo hi) (u.box r a b) h ∧ a*u.A < p7000 ∧ 6*r.y*a < p7000 ∧
    (let d : ℚ := badDegree r.x r.y
     let k : ℚ := badHeight r.y a b
     let t := u.tangent lo hi
     rat scale12 (capL hi)*d < 1 ∧
     t.μ*p7000*b + ((cost (rat scale12 (capL hi)*d)*d+1)*k+d) ≤ Dual.val r.rate*Census.scale)
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialCount -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def Shelf (d w : ℕ) :=
  Σ z : Fin d, Σ v : Fin (min (d-z.val) (w-2*z.val)), Fin (d-z.val-v.val)
instance (d w : ℕ) : Fintype (Shelf d w) := by unfold Shelf; infer_instance
def triRow (d w : ℕ) := ∑ v ∈ range (min d w), (d-v)
def jets (d w : ℕ) := ∑ z ∈ range d, triRow (d-z) (w-2*z)
theorem shelf_card (d w : ℕ) : Fintype.card (Shelf d w) = jets d w := by
  unfold Shelf jets triRow
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun z => ∑ v : Fin (min (d-z) (w-2*z)), (d-z-v.val))]
  apply sum_congr rfl
  intro z _
  rw [Fin.sum_univ_eq_sum_range (fun v => d-z-v)]
theorem triRow_formula (d w : ℕ) :
    2*triRow d w = min d w * (2*d+1-min d w) := by
  set n := min d w
  have hh : triRow d w + ∑ v ∈ range n, v = n*d := by
    unfold triRow;rw [← sum_add_distrib]
    trans ∑ _ ∈ range n, d
    · exact sum_congr rfl fun v hv => Nat.sub_add_cancel
        ((mem_range.mp hv).le.trans (min_le_left _ _))
    simp
  by_cases hn : n = 0
  · simp [triRow,← show n = min d w from rfl,hn]
  have he := sum_range_id_mul_two n
  have hx : 2*d+1-min d w+(n-1)=2*d := by omega
  change 2*triRow d w = n*(2*d+1-min d w)
  have : 2*triRow d w + n*(n-1) = n*(2*d+1-min d w)+n*(n-1) := by
    rw [← mul_add,hx,← he];nlinarith
  exact Nat.add_right_cancel this
theorem jets_next (d w : ℕ) :
    jets (d+1) w = triRow (d+1) w + jets d (w-2) := by
  unfold jets
  rw [sum_range_succ',add_comm]
  simp only [Nat.sub_zero,Nat.mul_zero]
  congr 1
  exact sum_congr rfl fun z _ => by
    rw [show d+1-(z+1)=d-z by omega,show w-2*(z+1)=w-2-2*z by omega]
def three (d : ℕ) := d*(d+1)*(d+2)
def jets6 (d w : ℕ) :=
  if 2*d ≤ w then three d
  else 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)+three (w-d-1)
theorem three_step (n : ℕ) : three n = three (n-1)+3*n*(n+1) := by
  cases n with
  | zero => rfl
  | succ n => rw [Nat.add_sub_cancel];unfold three;ring
def triBody (d w : ℕ) := 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)
theorem body_step (d w : ℕ) : triBody (d+1) w =
    triBody d (w-2)+3*w*(2*(d+1)+1-w) := by
  unfold triBody
  by_cases h : w ≤ 1
  · interval_cases w <;> simp <;> ring
  obtain ⟨u,hu⟩ : ∃ u, (w+1)/2=u+1 := ⟨(w+1)/2-1,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, (w+2)/2=v+1 := ⟨(w+2)/2-1,by omega⟩
  rw [hu,hv,show (w-2+1)/2=u by omega, show (w-2+2)/2=v by omega,
    show 2*d+1-(w-2)=2*(d+1)+1-w by omega,show w=u+v+1 by omega]
  ring
theorem jets6_formula (d w : ℕ) : jets6 d w = 6*jets d w := by
  induction d generalizing w with
  | zero => simp [jets6,three,jets]
  | succ d ih =>
    rw [jets_next,Nat.mul_add,show 6*triRow (d+1) w = 3*(2*triRow (d+1) w) by ring,
      triRow_formula,← ih]
    unfold jets6
    by_cases h : 2*(d+1) ≤ w
    · rw [ite_eq_left h,ite_eq_left (show 2*d ≤ w-2 by omega),min_eq_left (by omega),
        show 2*(d+1)+1-(d+1)=d+2 by omega]
      unfold three;ring
    rw [ite_eq_right h]
    by_cases hd : d = 0
    · subst d; interval_cases w <;> decide
    rw [ite_eq_right (show ¬2*d ≤ w-2 by omega)]
    change triBody (d+1) w + three _ = _ + (triBody d (w-2)+three _)
    rw [body_step]
    by_cases hw : w ≤ d+1
    · rw [min_eq_right hw,show w-(d+1)-1=0 by omega,show w-2-d-1=0 by omega]
      ring
    rw [min_eq_left (by omega)]
    obtain ⟨r,hr⟩ : ∃ r, w=d+r+2 := ⟨w-2-d,by omega⟩
    obtain ⟨t,ht⟩ : ∃ t, d=r+t := ⟨d-r,by omega⟩
    rw [show w-(d+1)-1=r by omega,show w-2-d-1=r-1 by omega,three_step r,
      show 2*(d+1)+1-w=t+1 by omega,show 2*(d+1)+1-(d+1)=d+2 by omega,hr,ht]
    ring
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialMass -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def rawMass (x y A B i j : ℕ) :=
  jets6 (88022-x*i-j) (28893-y*i-2*j) * (A-i)*(B-i)
def mass (q : Tray) (i j : ℕ) : ℚ := rawMass q.x q.y q.A q.B i j
def ShelfBox (q : Tray) (i j : ℕ) :=
  Shelf (88022-q.x*i-j) (28893-q.y*i-2*j) × Fin (q.a*(q.A-i)) × Fin (q.b*(q.B-i))
instance (q : Tray) (i j : ℕ) : Fintype (ShelfBox q i j) := by
  unfold ShelfBox; infer_instance
def toShelf (q : Tray) (i j : ℕ) (e : ↥({e | allowed q i j e} : Set Vector5)) : ShelfBox q i j := by
  have h : allowed q i j e.val := e.property
  unfold allowed at h
  refine ⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
    ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
  · rw [Nat.mul_sub];omega
  rw [Nat.mul_sub];omega
def ofShelf (q : Tray) (i j : ℕ) (z : ShelfBox q i j) : ↥({e | allowed q i j e} : Set Vector5) := by
  rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  refine ⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
  change u+v+w+q.x*i+j ≤ 88021 ∧ v+2*w+q.y*i+2*j ≤ 28892 ∧
    a+q.a*i < q.a*q.A ∧ b+q.b*i < q.b*q.B
  rw [Nat.mul_sub] at ha hb
  dsimp only at hv hu
  omega
def shelfEquiv (q : Tray) (i j : ℕ) :
    ↥({e | allowed q i j e} : Set Vector5) ≃ ShelfBox q i j where
  toFun := toShelf q i j
  invFun := ofShelf q i j
  left_inv := by
    intro e
    apply Subtype.ext
    ext k
    fin_cases k <;> rfl
  right_inv := by
    rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
    rfl
theorem bin_six (q : Tray) (i j : ℕ) :
    6*finrank Ω (bin q i j) = rawMass q.x q.y q.A q.B i j*q.a*q.b := by
  let := Fintype.ofEquiv _ (shelfEquiv q i j).symm
  rw [bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
    Fintype.card_congr (shelfEquiv q i j)]
  unfold ShelfBox
  rw [Fintype.card_prod,shelf_card,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,rawMass,jets6_formula]
  ring
theorem mass_six (q : Tray) (i j : ℕ) :
    6*(finrank Ω (bin q i j):ℚ) = mass q i j*q.a*q.b := by
  unfold mass
  exact_mod_cast bin_six q i j
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialGrid -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
variable {k l : ℕ}
def first (m : ℕ → ℕ → ℚ) (i j : ℕ) := m i j - m (i+1) j
def second (m : ℕ → ℕ → ℚ) (i j : ℕ) := m i j - m i (j+1)
def cellMass (m : ℕ → ℕ → ℚ) (i j : ℕ) := first m i j - first m i (j+1)
structure Grid (m : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ m i j
  anti : ∀ {i j k l}, i ≤ k → j ≤ l → m k l ≤ m i j
  horizontal : ∀ {i j k l}, i ≤ k → j ≤ l → first m k l ≤ first m i j
  vertical : ∀ {i j k l}, i ≤ k → j ≤ l → second m k l ≤ second m i j
theorem bin_anti (q : Tray) (hi : i ≤ k) (hj : j ≤ l) : bin q k l ≤ bin q i j := by
  intro Q hQ
  refine mem_bin.mpr ?_
  intro e he
  obtain ⟨hx,hy,ha,hb⟩ := mem_bin.mp hQ _ he
  have hx' := Nat.mul_le_mul_left q.x hi
  have hy' := Nat.mul_le_mul_left q.y hi
  have ha' := Nat.mul_le_mul_left q.a hi
  have hb' := Nat.mul_le_mul_left q.b hi
  unfold allowed
  omega
theorem bin_next :
    MvPolynomial.X 2 * Q ∈ bin q i j ↔ Q ∈ bin q i (j+1) := by
  rw [mem_bin,mem_bin,support_X_mul,forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  change allowed q i j (Finsupp.single 2 1 + e) ↔ _
  simp [allowed]
  omega
theorem strip_rank {U V U' V' : System} [Module.Finite Ω U] [Module.Finite Ω V]
    [Module.Finite Ω U'] [Module.Finite Ω V']
    (hf : F ≠ 0) (h : V ≤ U) (hu : ∀ Q, F*Q ∈ U ↔ Q ∈ U')
    (hv : ∀ Q, F*Q ∈ V ↔ Q ∈ V') :
    finrank Ω V + finrank Ω U' ≤ finrank Ω U + finrank Ω V' := by
  have he : V ⊓ times F U' = times F V' := by
    ext Q
    constructor
    · rintro ⟨hv',R',_,rfl⟩
      exact ⟨_,(hv R').mp hv',rfl⟩
    rintro ⟨R',hR,rfl⟩
    have hp := (hv R').mpr hR
    exact ⟨hp,_,(hu R').mp (h hp),rfl⟩
  have hl : V ⊔ times F U' ≤ U := by
    refine sup_le h ?_
    rintro _ ⟨R',hR,rfl⟩
    exact (hu R').mpr hR
  have hh := Submodule.finrank_sup_add_finrank_inf_eq V (times F U')
  rw [he,rank_times hf,rank_times hf] at hh
  exact hh.symm.trans_le (Nat.add_le_add_right (Submodule.finrank_mono hl) _)
theorem mass_add {s t : ℕ} (ha : 0 < q.a) (hb : 0 < q.b)
    (hr : finrank Ω (bin q i j)+finrank Ω (bin q k l) ≤
      finrank Ω (bin q s t)+finrank Ω (bin q A B)) :
    mass q i j+mass q k l ≤ mass q s t+mass q A B := by
  apply le_of_mul_le_mul_right _ (show 0 < (q.b:ℚ) by exact_mod_cast hb)
  apply le_of_mul_le_mul_right _ (show 0 < (q.a:ℚ) by exact_mod_cast ha)
  rw [mul_right_comm _ (q.b:ℚ),mul_right_comm _ (q.b:ℚ)]
  simp only [add_mul,← mass_six,← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num)
theorem mass_grid (p : PlaneLaw P F d) (ha : 0 < planeA F) (hb : 0 < planeB F) :
    Grid (mass (tray F A B)) := by
  let q := tray F A B
  have sub_le_sub_iff_add_le_add (a b c d : ℚ) : a-b ≤ c-d ↔ a+d ≤ c+b := by
    constructor <;> intro <;> linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _,?_,?_,?_⟩
  · intro i j k l hi hj
    exact le_of_add_le_add_right (mass_add (q:=q) (k:=0) (l:=0) (A:=0) (B:=0) ha hb
      (Nat.add_le_add_right (Submodule.finrank_mono (bin_anti q hi hj)) _))
  · intro i j k l hi hj
    rw [first,first,sub_le_sub_iff_add_le_add]
    exact mass_add ha hb (strip_rank p.prime.ne_zero (bin_anti q hi hj)
      (fun _ => mul_bin p) (fun _ => mul_bin p))
  · intro i j k l hi hj
    rw [second,second,sub_le_sub_iff_add_le_add]
    exact mass_add ha hb (strip_rank (X_ne_zero 2) (bin_anti q hi hj)
      (fun _ => bin_next) (fun _ => bin_next))
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialGate -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
abbrev Form := ℕ → ℕ → ℚ
variable {m W : Form} {k t : ℕ}
theorem grid_zero_at (q : Tray) (h : q.x*i+j ≥ 88022 ∨ q.y*i+2*j ≥ 28893 ∨
    q.A ≤ i ∨ q.B ≤ i) : mass q i j = 0 := by
  unfold mass rawMass
  rcases h with h|h|h|h
  · rw [show 88022-q.x*i-j = 0 by omega];simp [jets6,three]
  · rw [show 28893-q.y*i-2*j = 0 by omega]
    generalize 88022-q.x*i-j = l
    cases l <;> simp [jets6,three]
  · simp [Nat.sub_eq_zero_of_le h]
  simp [Nat.sub_eq_zero_of_le h]
theorem last_column (q : Tray) (i : ℕ) (hj : 14447 ≤ j) : first (mass q) i j = 0 := by
  have hf (l : ℕ) : mass q l j = 0 := grid_zero_at _ (Or.inr (Or.inl (by omega)))
  rw [first,hf,hf,sub_zero]
theorem Grid.cell_nonneg (h : Grid m) (i j : ℕ) : 0 ≤ cellMass m i j :=
  sub_nonneg.mpr (h.horizontal le_rfl (Nat.le_succ _))
theorem sum_backward (f : ℕ → ℚ) (k t : ℕ) :
    ∑ j ∈ range t, (f (k+j) - f (k+j+1)) = f k-f (k+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih,show k+t.succ=k+t+1 by omega];ring
def paid (m W : Form) (n i : ℕ) :=
  ∑ j ∈ range 14447, if (n+1:ℚ) ≤ W i j then cellMass m i j else 0
theorem paid_le (hg : Grid (mass q)) (hw : Monotone (W i))
    (hk : k = 14447 ∨ (n+1:ℚ) ≤ W i k) : first (mass q) i k ≤ paid (mass q) W n i := by
  have hp (j : ℕ) : 0 ≤ if (n+1:ℚ) ≤ W i j then cellMass (mass q) i j else 0 :=
    ite_nonneg (hg.cell_nonneg ..) le_rfl
  by_cases hl : 14447 ≤ k
  · rw [last_column q i hl]
    exact sum_nonneg (fun j _ => hp j)
  have hk' := hk.resolve_left (fun h => hl h.ge)
  have he : 14447 = k + (14447-k) := (Nat.add_sub_of_le (by omega)).symm
  unfold paid
  rw [he,sum_range_add]
  apply le_add_of_nonneg_of_le (sum_nonneg fun j _ => hp j)
  trans ∑ j ∈ range (14447-k), cellMass (mass q) i (k+j)
  · unfold cellMass
    rw [sum_backward,←he,last_column q i le_rfl,sub_zero]
  apply sum_le_sum
  intro j _
  rw [ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem steps_le {t : ℕ} {c w : ℚ} (hc : 0 ≤ c) (hw : 0 ≤ w) :
    (∑ n ∈ range t, if (n+1:ℚ) ≤ w then c else 0) ≤ w*c := by
  by_cases h : (t : ℚ) ≤ w
  · exact (sum_le_sum (s:=range t) (g:=fun _ => c)
      (fun _ _ => by split <;> first | exact le_rfl | exact hc)).trans (by
        rw [sum_const,card_range,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right h hc)
  cases t with
  | zero => simp;exact mul_nonneg hw hc
  | succ t =>
    rw [sum_range_succ,ite_eq_right (show ¬ (t+1:ℚ) ≤ w by simpa using h),add_zero]
    exact steps_le hc hw
def mean (m W : Form) (k : ℕ) := ∑ i ∈ range k, ∑ j ∈ range 14447, W i j * cellMass m i j
theorem payments (hg : Grid m) (hw : ∀ i < k, ∀ j, 0 ≤ W i j) :
    (∑ n ∈ range t, ∑ i ∈ range k, paid m W n i) ≤ mean m W k := by
  unfold paid mean
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  exact sum_le_sum fun j _ => steps_le (hg.cell_nonneg ..) (hw _ (mem_range.mp hi) _)
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialAverage -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
structure Placed (m : Form) (n : ℕ) : Prop extends Grid m where
  right : ∀ i j, n ≤ i → m i j = 0
  top : ∀ i j, 14447 ≤ j → m i j = 0
def flag (a b : ℕ) : Form := fun i j => if a ≤ i ∧ b ≤ j then 1 else 0
theorem sum_tail (f : ℕ → ℚ) (a n : ℕ) (ht : ∀ i, n ≤ i → f i = 0) :
    ∑ i ∈ range n, (if a ≤ i then f i-f (i+1) else 0) = f a := by
  by_cases h : a ≤ n
  · rw [← Nat.add_sub_of_le h,sum_range_add]
    have hl : ∑ i ∈ range a, (if a ≤ i then f i-f (i+1) else 0) = 0 := by
      exact sum_eq_zero fun i hi => ite_eq_right (mem_range.mp hi).not_ge
    rw [hl,zero_add,←sub_zero (f a)]
    trans ∑ i ∈ range (n-a), (f (a+i)-f (a+i+1))
    · exact sum_congr rfl fun i _ => ite_eq_left (Nat.le_add_right ..)
    rw [sum_backward,Nat.add_sub_of_le h,ht n le_rfl]
  rw [ht _ (le_of_not_ge h)]
  exact sum_eq_zero fun i hi => ite_eq_right (fun hx => h (hx.trans (mem_range.mp hi).le))
theorem Placed.flag_sum (p : Placed m n) (a b : ℕ) : mean m (flag a b) n = m a b := by
  unfold mean
  rw [← sum_tail (fun i => m i b) a n (fun i => p.right i b)]
  apply sum_congr rfl
  intro i _
  by_cases h : a ≤ i
  · rw [ite_eq_left h]
    change _ = first m i b
    rw [← sum_tail (first m i) b 14447 (fun j hj => by rw [first,p.top i j hj,p.top (i+1) j hj,sub_zero])]
    apply sum_congr rfl
    intro j _
    simp [flag,h,cellMass,ite_mul]
  simp [flag,h]
theorem Grid.mean_le (p : Grid m) (h : ∀ i < n, ∀ j < 14447, W i j ≤ V i j) :
    mean m W n ≤ mean m V n := by
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (h i (mem_range.mp hi) j (mem_range.mp hj)) (p.cell_nonneg i j)
theorem mean_add (m W V : Form) (n : ℕ) :
    mean m (fun i j => W i j + V i j) n = mean m W n + mean m V n := by
  simp only [mean,add_mul,sum_add_distrib]
theorem mean_mul (m W : Form) (c : ℚ) (n : ℕ) :
    mean m (fun i j => c * W i j) n = c * mean m W n := by
  simp only [mean,mul_assoc,Finset.mul_sum]
theorem mean_series (m : Form) (f : ℕ → Form) (k n : ℕ) :
    mean m (fun i j => ∑ a ∈ range k, f a i j) n = ∑ a ∈ range k, mean m (f a) n := by
  induction k with
  | zero => simp [mean]
  | succ k ih =>
    simp only [sum_range_succ]
    rw [mean_add,ih]
def series (n : ℕ) (f : ℕ → ℚ) := ∑ i ∈ range n, f (i+1)
theorem tally (i n : ℕ) (hi : i ≤ n) :
    ∑ j ∈ range n, (if j+1 ≤ i then (1:ℚ) else 0) = i := by
  rw [← Nat.add_sub_of_le hi,sum_range_add]
  have h : ∑ j ∈ range i, (if j+1 ≤ i then (1:ℚ) else 0) = ∑ _ ∈ range i, (1:ℚ) :=
    sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
  rw [h,sum_const,card_range,nsmul_eq_mul,mul_one]
  apply add_eq_left.mpr
  exact sum_eq_zero fun j _ => ite_eq_right (by omega)
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialColumn -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
def squareSum (n : ℕ) := n*(n-1)*(2*n-1)
def column (A B j : ℕ) := A*B*73576*squareSum (14447-j)
theorem squares6 (n : ℕ) : ∑ i ∈ range n, 6*(n-(i+1))^2 = squareSum n := by
  induction n with
  | zero => simp [squareSum]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
    cases n with
    | zero => rfl
    | succ n =>
      unfold squareSum
      rw [Nat.add_sub_cancel,Nat.add_sub_cancel,show 2*(n+1+1)-1=2*n+3 by omega,
        show 2*(n+1)-1=2*n+1 by omega]
      ring
theorem initial_jets (j : ℕ) :
    jets6 (88022-j) (28893-2*j) = 6*(14447-j)^2*73576 := by
  by_cases h : j ≤ 14446
  · rw [jets6,ite_eq_right (by omega),show (28893-2*j+1)/2=14447-j by omega,
      show (28893-2*j+2)/2=14447-j by omega,show 2*(88022-j)+1-(28893-2*j)=147152 by omega,
      show 28893-2*j-(88022-j)-1=0 by omega]
    unfold three;ring
  rw [show 28893-2*j=0 by omega,show 14447-j=0 by omega]
  cases 88022-j <;> simp [jets6,three]
theorem first_mass (q : Tray) :
    mass q 0 0 = 6*(q.A:ℚ)*q.B*15356474362984 := by
  unfold mass rawMass
  simp only [Nat.mul_zero,Nat.sub_zero]
  rw [show jets6 88022 28893 = 6*15356474362984 by decide]
  push_cast
  ring
theorem first_column (q : Tray) (k : ℕ) :
    series (14447-k) (fun j => mass q 0 (k+j)) = column q.A q.B k := by
  unfold series column
  rw [← squares6,Finset.mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  unfold mass rawMass
  simp only [Nat.mul_zero,Nat.sub_zero,initial_jets]
  simp only [← Nat.sub_sub]
  push_cast
  ring
theorem first_full (q : Tray) : series 14447 (mass q 0) = column q.A q.B 0 := by
  simpa only [Nat.sub_zero,Nat.zero_add] using first_column q 0
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialRoof -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
structure Roof where
  c : ℚ
  u : ℚ
  v : ℚ
  t : ℚ
  z : ℚ
  y : ℕ
def Roof.tail (r : Roof) (i j : ℕ) :=
  max (0:ℚ) (r.t*j - r.z*(28892-r.y*(i:ℚ)))
def Roof.value (r : Roof) (i j : ℕ) := r.c + r.u*i + r.v*j + r.tail i j
structure Stable (r : Roof) (n : ℕ) : Prop where
  c : 0 ≤ r.c
  endPt : 0 ≤ r.c+r.u*n
  v : 0 ≤ r.v
  t : 0 ≤ r.t
  z : 0 ≤ r.z
def Stops (r : Roof) (L : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i ≤ n, L i = 0 ∨ r.t*(L i) ≤ r.z*(28892-r.y*(i:ℚ))
variable {r : Roof} {L : ℕ → ℕ}
theorem Stable.mono (p : Stable r n) (i : ℕ) : Monotone (r.value i) := by
  intro a b h
  have hh : (a:ℚ) ≤ b := by exact_mod_cast h
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh p.v))
    (max_le_max le_rfl (sub_le_sub_left_or_right (mul_le_mul_of_nonneg_left hh p.t)))
  where sub_le_sub_left_or_right {a b c : ℚ} (h : a ≤ b) : a-c ≤ b-c := by linarith
theorem Stable.nonneg (p : Stable r n) (hi : i ≤ n) (j : ℕ) : 0 ≤ r.value i j := by
  refine add_nonneg (add_nonneg ?_ (mul_nonneg p.v (Nat.cast_nonneg _))) (le_max_left ..)
  rcases le_total 0 r.u with h|h
  · exact add_nonneg p.c (mul_nonneg h (Nat.cast_nonneg _))
  exact p.endPt.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left (by exact_mod_cast hi) h))
theorem Stable.baseline (p : Stable r n) (h : Stops r L n) (hj : j ≤ 14447) :
    r.tail 0 j ≤ r.t * (∑ b ∈ range (14447-L 0), flag 0 (L 0+(b+1)) i j) := by
  have he : ∑ b ∈ range (14447-L 0), flag 0 (L 0+(b+1)) i j = ((j-L 0:ℕ):ℚ) := by
    rw [← tally (j-L 0) (14447-L 0) (by omega)]
    apply sum_congr rfl
    intro b _
    have hb : L 0+(b+1) ≤ j ↔ b+1 ≤ j-L 0 := by omega
    simp [flag,hb]
  rw [he,Roof.tail,Nat.cast_zero,mul_zero,sub_zero]
  apply max_le (mul_nonneg p.t (Nat.cast_nonneg _))
  have he' : r.t*L 0 ≤ r.z*28892 := by
    rcases h 0 (Nat.zero_le _) with hl|hl
    · rw [hl,Nat.cast_zero,mul_zero];exact mul_nonneg p.z (by norm_num)
    simpa using hl
  have hj' : (j:ℚ) ≤ L 0 + ((j-L 0:ℕ):ℚ) := by exact_mod_cast (show j ≤ L 0+(j-L 0) by omega)
  linarith only [he',mul_le_mul_of_nonneg_left hj' p.t]
theorem Stable.advance (p : Stable r n) (h : Stops r L n)
    (hi : i+1 ≤ n) (j : ℕ) :
    r.tail (i+1) j ≤ r.tail i j + r.z*r.y * flag (i+1) (L (i+1)) (i+1) j := by
  have hz := mul_nonneg p.z (Nat.cast_nonneg (α:=ℚ) r.y)
  unfold Roof.tail flag
  split
  next =>
    rw [mul_one,Nat.cast_add,Nat.cast_one]
    apply max_le (add_nonneg (le_max_left ..) hz)
    linarith only [le_max_right (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))]
  next hh =>
    rw [mul_zero,add_zero]
    have hl : j < L (i+1) := by omega
    have hd := (h (i+1) hi).resolve_left (by omega)
    have hm := mul_le_mul_of_nonneg_left (show (j:ℚ) ≤ L (i+1) by exact_mod_cast hl.le) p.t
    exact max_le (le_max_left ..) ((sub_nonpos.mpr (hm.trans hd)).trans (le_max_left ..))
theorem Stable.tails (p : Stable r n) (h : Stops r L n)
    (hi : i ≤ n) (j : ℕ) :
    r.tail i j ≤ r.tail 0 j + r.z*r.y*(∑ a ∈ range i, flag (a+1) (L (a+1)) i j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,mul_add,←add_assoc]
    refine (p.advance h hi j).trans (add_le_add ?_ le_rfl)
    have he : (∑ a ∈ range i, flag (a+1) (L (a+1)) (i+1) j) =
        ∑ a ∈ range i, flag (a+1) (L (a+1)) i j := by
      exact sum_congr rfl fun a ha => by
        have := mem_range.mp ha
        simp [flag,show a+1 ≤ i by omega,show a+1 ≤ i+1 by omega]
    rw [he]
    exact ih (by omega)
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialMoment -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
variable {r : Roof} {L : ℕ → ℕ}
def counter (r : Roof) (n : ℕ) (L : ℕ → ℕ) : Form := fun i j =>
  r.c*flag 0 0 i j +
  r.u*(∑ a ∈ range n, flag (a+1) 0 i j) +
  r.v*(∑ b ∈ range 14447, flag 0 (b+1) i j) +
  (r.t*(∑ b ∈ range (14447-L 0), flag 0 (L 0+(b+1)) i j) +
   r.z*r.y*(∑ a ∈ range n, flag (a+1) (L (a+1)) i j))
def ledger (r : Roof) (m : Form) (n : ℕ) (L : ℕ → ℕ) :=
  r.c*m 0 0 +
  r.u*series n (fun i => m i 0) +
  r.v*series 14447 (m 0) +
  (r.t*series (14447-L 0) (fun j => m 0 (L 0+j)) +
   r.z*r.y*series n (fun i => m i (L i)))
private theorem tally_column (i j m : ℕ) (hj : j ≤ m) :
    ∑ b ∈ range m, flag 0 (b+1) i j = j := by
  simpa only [flag, Nat.zero_le, true_and] using tally j m hj
theorem Stable.to_counter (p : Stable r n) (h : Stops r L n)
    (hi : i ≤ n) (hj : j ≤ 14447) : r.value i j ≤ counter r n L i j := by
  have he : ∑ a ∈ range n, flag (a+1) 0 i j = i := by
    simpa [flag] using tally _ _ hi
  have hf : ∑ b ∈ range 14447, flag 0 (b+1) i j = j := by
    exact tally_column i j _ hj
  unfold counter Roof.value
  rw [he,hf,show flag 0 0 i j = 1 by simp [flag],mul_one]
  refine add_le_add le_rfl ((p.tails h hi j).trans (add_le_add (p.baseline h hj)
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.z (Nat.cast_nonneg _)))))
  exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun a _ _ => by simp [flag];split <;> norm_num
theorem flags_mean (p : Placed m n) (a b : ℕ → ℕ) (k : ℕ) :
    mean m (fun i j => ∑ t ∈ range k, flag (a t) (b t) i j) n =
    ∑ t ∈ range k, m (a t) (b t) := by
  rw [mean_series m (fun t => flag (a t) (b t))]
  exact sum_congr rfl (fun t _ => p.flag_sum ..)
theorem Stable.to_ledger (p : Stable r n) (h : Stops r L n)
    (g : Placed m n) : mean m r.value n ≤ ledger r m n L := by
  refine (g.mean_le (fun i hi j hj => p.to_counter h hi.le hj.le)).trans_eq ?_
  unfold counter ledger series
  simp only [mean_add,mean_mul,flags_mean g,g.flag_sum]
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisPitch -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
def denRoof := 2*scale12^2
structure Pitch where
  c : ℕ
  u : ℕ
  v : ℕ
  t : ℕ
  z : ℕ
  y : ℕ
def Cue.pitch (u : Cue) (r : Ticket) (lo hi : ℕ) : Pitch :=
  let x := r.x
  let y := r.y
  let e := capE lo
  let d := 2*x*y-y^2
  let α := u.slope hi + u.α
  let z := e*(α*(d-x)+u.β*(2*y-1))
  let c := 2*e*(α*(y*88021+(x-y)*28892)+u.β*(y*u.B+28893))
  let b := 2*e*(α*d+2*u.β*y)
  let v₀ := denRoof-2*e*(α*(2*x-y)+2*u.β)
  let v := max v₀ (2*z)
  ⟨c,b,v,1,0,y⟩
def Pitch.roof (d : Pitch) : Roof :=
  ⟨d.c,(denRoof:ℚ)-d.u,d.v,d.t,d.z,d.y⟩
def Pitch.stop (d : Pitch) (i : ℕ) := d.z*(28892-d.y*i)/d.t
def Pitch.good (d : Pitch) (q : Tray) (p k : ℕ) : Bool :=
  let n := p*k
  decide (0 < d.t ∧ 3 ≤ p ∧ p%2=1 ∧ d.u*n ≤ d.c+denRoof*n ∧
    (88022 ≤ q.x*n ∨ 28893 ≤ q.y*n ∨ q.A ≤ n ∨ q.B ≤ n))
def ink (q : Tray) : ℕ → ℕ → ℕ := rawMass q.x q.y q.A q.B
def flatUnits (q : Tray) (p l : ℕ) (up : Bool) : ℕ :=
  if up then 2*((p-1)*ink q l 0+(p+1)*ink q (l+p) 0)
  else 4*p*ink q (l+(p+1)/2) 0
def diagUnits (q : Tray) (p l a b : ℕ) : ℕ :=
  (p-2)*ink q l a+(p+2)*ink q (l+p) b+p*(ink q l b+ink q (l+p) a)
def Pitch.flat (d : Pitch) (q : Tray) (p k : ℕ) :=
  sumN k fun i => flatUnits q p (p*i) (decide (d.u ≤ denRoof))
def Pitch.diag (d : Pitch) (q : Tray) (p k : ℕ) :=
  sumN k fun i =>
    let l := p*i
    let j := d.stop (l+p)
    diagUnits q p l (if j = 0 then 0 else d.stop l-1) (j-1)
def wall (q : Tray) := 6*q.A*q.B*15356474362984
def Pitch.units (d : Pitch) (q : Tray) (p k : ℕ) :=
  4*d.c*wall q + denRoof*d.flat q p k +
  4*d.v*column q.A q.B 0 + 4*d.t*column q.A q.B (d.stop 0) +
  d.z*d.y*d.diag q p k - d.u*d.flat q p k
def costCheck (lo A B cap wall : ℕ) : Bool :=
  let w := 4*denRoof*wall
  decide (3*cap*A*B*band.start*15356474362984 + w*(A+B)*baseCost <
    w*A*B*principal opening)
def Cue.test (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  let q := u.box r r.al r.bl
  let d := u.pitch r lo hi
  u.pre r lo hi && d.good q u.step u.num &&
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
def easyCheck (lo : ℕ) (r : Ticket) : Bool :=
  decide (251*Dual.unit ≤ r.rate) ||
  decide (r.x = 4 ∧ r.y = 1 ∧ r.bh ≤ 30 ∧
    392000*(2130706433*r.bh+30100) ≤ r.rate*10000000) ||
  decide (3 ≤ r.y ∧ 0 < tinyFee r.x r.y ∧
    smallCost lo r.x r.y r.bh ≤ r.rate*10000000)
def checkBook (v : Book) (w : ℕ → Cue) (lo hi i : ℕ) : Bool :=
  let r := v.row i
  easyCheck lo r || (w i).test r lo hi
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialConvex -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
variable {f : ℕ → ℚ} {l p : ℕ}
def ConvexSeq (f : ℕ → ℚ) := Antitone (fun i => f i - f (i+1))
theorem ConvexSeq.lower (h : ConvexSeq f) (i j : ℕ) :
    f i + ((i:ℚ)-j)*(f i - f (i+1)) ≤ f j := by
  rcases le_total i j with h₁|h₁
  · have hh : ∑ s ∈ range (j-i), (f (i+s)-f (i+s+1)) ≤
        ∑ _ ∈ range (j-i), (f i-f (i+1)) :=
      sum_le_sum fun s _ => h (Nat.le_add_right ..)
    rw [sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
    linarith only [hh]
  have hh : ∑ _ ∈ range (i-j), (f i-f (i+1)) ≤
      ∑ s ∈ range (i-j), (f (j+s)-f (j+s+1)) :=
    sum_le_sum fun s hs => h (show j+s ≤ i from by have := mem_range.mp hs;omega)
  rw [sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
  linarith only [hh]
theorem ConvexSeq.chord (h : ConvexSeq f) (ha : Antitone f) (hk : k ≤ p)
    (hh : ((p:ℚ)-k)*i + (k:ℚ)*j ≤ (p:ℚ)*l) :
    (p:ℚ)*f l ≤ ((p:ℚ)-k)*f i + (k:ℚ)*f j := by
  have ht := sub_nonneg.mpr (show (k:ℚ) ≤ p by exact_mod_cast hk)
  have h₁ := mul_le_mul_of_nonneg_left (h.lower l i) ht
  have h₂ := mul_le_mul_of_nonneg_left (h.lower l j) (Nat.cast_nonneg (α:=ℚ) k)
  have h₃ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (ha (Nat.le_succ l)))
  linarith only [h₁,h₂,h₃]
theorem Grid.xconvex (g : Grid m) (j : ℕ) : ConvexSeq (fun i => m i j) :=
  fun _ _ hi => g.horizontal hi le_rfl
theorem Grid.yconvex (g : Grid m) (i : ℕ) : ConvexSeq (m i) :=
  fun _ _ hj => g.vertical le_rfl hj
theorem Grid.cross (g : Grid m) (l p : ℕ) (h : b ≤ a) :
    0 ≤ m l b + m (l+p) a - m l a - m (l+p) b := by
  have hh : ∑ k ∈ range p, (m (l+k) a - m (l+k+1) a) ≤
      ∑ k ∈ range p, (m (l+k) b - m (l+k+1) b) :=
    sum_le_sum fun _ _ => g.horizontal le_rfl h
  rw [sum_backward (fun i => m i a),sum_backward (fun i => m i b)] at hh
  linarith only [hh]
theorem Grid.line_bound (g : Grid m) (l : ℕ) (hk : k ≤ p) (j : ℕ) :
    (p:ℚ)*m (l+k) j ≤ ((p:ℚ)-k)*m l j + (k:ℚ)*m (l+p) j := by
  apply (g.xconvex j).chord (fun i k hi => g.anti hi le_rfl) hk
  push_cast;exact le_of_eq (by ring)
theorem Grid.diagonal (g : Grid m) (hp : 0 < p) (hk : k ≤ p)
    (l : ℕ) (hab : b ≤ a) (hj : ((p:ℚ)-k)*a + (k:ℚ)*b ≤ (p:ℚ)*j) :
    4*(p:ℚ)*m (l+k) j ≤ 4*((p:ℚ)-k)*m l a + 4*(k:ℚ)*m (l+p) b +
      p*(m l b + m (l+p) a - m l a - m (l+p) b) := by
  have h₁ := g.line_bound l hk j
  have h₂ (i : ℕ) := (g.yconvex i).chord (fun a b ha => g.anti le_rfl ha) hk hj
  have ht := sub_nonneg.mpr (show (k:ℚ) ≤ p by exact_mod_cast hk)
  have he := mul_nonneg (sq_nonneg ((p:ℚ)-2*k)) (g.cross l p hab)
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℚ) by exact_mod_cast hp)
  linarith only [he,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) p),
    mul_le_mul_of_nonneg_left (h₂ l) ht,mul_le_mul_of_nonneg_left (h₂ (l+p)) (Nat.cast_nonneg (α:=ℚ) k)]
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialPanel -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
variable {f : ℕ → ℚ} {l p : ℕ}
theorem sum_inc (p : ℕ) : 2*(∑ i ∈ range p, ((i+1:ℕ):ℚ)) = (p:ℚ)*(p+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    linarith only [ih]
def segment (f : ℕ → ℚ) (l p : ℕ) := ∑ i ∈ range p, f (l+(i+1))
theorem segment_le (hp : 0 < p) {a b c : ℚ}
    (hs : ∀ k, 1 ≤ k → k ≤ p → 4*(p:ℚ)*f (l+k) ≤
        4*((p:ℚ)-k)*a + 4*(k:ℚ)*b + p*c) :
    4*segment f l p ≤ 2*(((p:ℚ)-1)*a + (p+1)*b) + p*c := by
  have h := sum_le_sum (s:=range p) fun i hi => hs (i+1) (Nat.succ_pos _) (mem_range.mp hi)
  simp only [← Finset.mul_sum,sum_add_distrib,← Finset.sum_mul,sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < p by exact_mod_cast hp)
  unfold segment
  linarith only [h,congrArg (· * a) (sum_inc p),congrArg (· * b) (sum_inc p)]
theorem flat_segment (g : Grid m) (hp : 0 < p) (l : ℕ) :
    4*segment (fun i => m i 0) l p ≤
      2*(((p:ℚ)-1)*m l 0 + (p+1)*m (l+p) 0) := by
  refine (segment_le (a:=m l 0) (b:=m (l+p) 0) (c:=0) hp ?_).trans_eq (by ring)
  intro k _ hk
  linarith only [g.line_bound l hk 0]
theorem low_segment (h : ConvexSeq f) (hp : p % 2 = 1) (l : ℕ) :
    4*p*f (l+(p+1)/2) ≤ 4*segment f l p := by
  let c := l+(p+1)/2
  have hs := sum_le_sum (s:=range p) fun i _ => h.lower c (l+(i+1))
  simp only [sum_add_distrib,← Finset.sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  have ht : (∑ i ∈ range p, ((l+(i+1):ℕ):ℚ)) = (p:ℚ)*c := by
    have he : 2*c=2*l+(p+1) := by unfold c;omega
    have he' : 2*(c:ℚ) = 2*l+(p+1) := by exact_mod_cast he
    simp only [Nat.cast_add l,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    linarith only [sum_inc p,congrArg (· * (p:ℚ)) he']
  rw [ht,sub_self,zero_mul,add_zero] at hs
  change 4*(p:ℚ)*f c ≤ _
  unfold segment
  linarith only [hs]
theorem diagonal_segment (g : Grid m) (hp : 0 < p) (hab : b ≤ a) {L : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ k → k ≤ p → ((p:ℚ)-k)*a + (k:ℚ)*b ≤ (p:ℚ)*L (l+k)) :
    4*segment (fun i => m i (L i)) l p ≤
      ((p:ℚ)-2)*m l a + (p+2)*m (l+p) b + p*(m l b+m (l+p) a) := by
  refine (segment_le (a:=m l a) (b:=m (l+p) b)
    (c:=m l b + m (l+p) a - m l a - m (l+p) b) hp ?_).trans_eq (by ring)
  intro k hk hk'
  exact g.diagonal hp hk' l hab (hj k hk hk')
theorem total_segments (f : ℕ → ℚ) (p n : ℕ) :
    ∑ j ∈ range n, segment f (p*j) p = series (p*n) f := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,series,series,sum_range_add]
    simp only [segment,Nat.add_assoc]
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisStop -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem Pitch.stable (h : d.good q p n = true) : Stable d.roof (p*n) := by
  obtain ⟨_,_,_,he,_⟩ := of_decide_eq_true h
  refine ⟨Nat.cast_nonneg _,?_,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  have h' := Nat.cast_le (α:=ℚ) |>.mpr he
  simp only [roof,Nat.cast_mul,Nat.cast_add] at h' ⊢
  linarith only [h']
theorem Pitch.stop_anti (d : Pitch) : Antitone d.stop := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
    (Nat.mul_le_mul_left d.y h) _))
theorem Pitch.stop_cap (h : d.stop i ≠ 0) : d.y*i ≤ 28892 := by
  by_contra! hh
  exact h (by simp [stop,Nat.sub_eq_zero_of_le hh.le])
theorem Pitch.left_stop (hi : d.y*i ≤ 28892) :
    (d.t:ℚ)*d.stop i ≤ d.z*(28892-d.y*(i:ℚ)) := by
  have h : d.t*d.stop i ≤ d.z*(28892-d.y*i) := Nat.mul_div_le _ _
  have hh := Nat.cast_le (α:=ℚ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat] at hh
  exact hh
theorem Pitch.stops (d : Pitch) (n : ℕ) : Stops d.roof d.stop n := by
  intro i _
  by_cases h : d.stop i = 0
  · exact .inl h
  exact .inr (left_stop (stop_cap h))
theorem Pitch.right_stop (ht : 0 < d.t) (hi : d.y*i ≤ 28892) :
    d.z*(28892-d.y*(i:ℚ)) ≤ (d.t:ℚ)*(d.stop i+1) := by
  have h : d.z*(28892-d.y*i) < (d.stop i+1)*d.t :=
    (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have hh := Nat.cast_le (α:=ℚ) |>.mpr h.le
  rw [Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,mul_comm (d.stop i+1:ℚ)] at hh
  exact hh
theorem Pitch.chord (ht : 0 < d.t) (l : ℕ) (hk : k ≤ p) :
    ((p:ℚ)-k)*((if d.stop (l+p) = 0 then 0 else d.stop l-1:ℕ):ℚ) +
    (k:ℚ)*((d.stop (l+p)-1:ℕ):ℚ) ≤ (p:ℚ)*d.stop (l+k) := by
  by_cases h : d.stop (l+p) = 0
  · simp [h];positivity
  have hp := stop_cap h
  have hl := (Nat.mul_le_mul_left d.y (Nat.le_add_right l p)).trans hp
  have hs := (Nat.mul_le_mul_left d.y (Nat.add_le_add_left hk l)).trans hp
  have ha : 1 ≤ d.stop (l+p) := Nat.pos_of_ne_zero h
  have hb := ha.trans (d.stop_anti (Nat.le_add_right l p))
  rw [ite_eq_right h,Nat.cast_sub hb,Nat.cast_sub ha,Nat.cast_one]
  have he := sub_nonneg.mpr (show (k:ℚ) ≤ p by exact_mod_cast hk)
  have h₁ := mul_le_mul_of_nonneg_left (left_stop hl) he
  have h₂ := mul_le_mul_of_nonneg_left (left_stop hp) (Nat.cast_nonneg (α:=ℚ) k)
  have h₃ := mul_le_mul_of_nonneg_left (right_stop ht hs) (Nat.cast_nonneg (α:=ℚ) p)
  apply le_of_mul_le_mul_left _ (show 0 < (d.t:ℚ) by exact_mod_cast ht)
  rw [Nat.cast_add l p] at h₂
  rw [Nat.cast_add l k] at h₃
  linarith only [h₁,h₂,h₃]
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisArea -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem Pitch.placed (h : d.good q p n = true) (g : Grid (mass q)) :
    Placed (mass q) (p*n) := by
  obtain ⟨_,_,_,_,hz⟩ := of_decide_eq_true h
  refine ⟨g,?_,fun i j hj => grid_zero_at _ (Or.inr (Or.inl (by omega)))⟩
  intro i j hi
  have he : mass q (p*n) 0 = 0 := grid_zero_at _ (by simpa using hz)
  exact le_antisymm ((g.anti hi (Nat.zero_le j)).trans_eq he) (g.nonneg ..)
theorem Pitch.flat_segment (h : d.good q p n = true) (g : Grid (mass q)) (l : ℕ) :
    d.roof.u*(4*segment (fun i => mass q i 0) l p) ≤
      d.roof.u * flatUnits q p l (decide (d.u ≤ denRoof)) := by
  obtain ⟨_,hp,hp',_,_⟩ := of_decide_eq_true h
  by_cases hd : d.u ≤ denRoof
  · have hs : 0 ≤ d.roof.u := sub_nonneg.mpr (by exact_mod_cast hd)
    apply mul_le_mul_of_nonneg_left _ hs
    have hh := Sea.flat_segment g (by omega : 0 < p) l
    simp only [flatUnits,decide_eq_true hd,ite_true,Nat.cast_mul,Nat.cast_add,Nat.cast_sub
      (show 1 ≤ p by omega),Nat.cast_one,Nat.cast_ofNat]
    exact hh
  have hs : d.roof.u ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hd))
  apply mul_le_mul_of_nonpos_left _ hs
  have hh := low_segment (g.xconvex 0) hp' l
  simp only [flatUnits,decide_eq_false hd,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
  exact hh
theorem Pitch.flat_sum (h : d.good q p n = true) (g : Grid (mass q)) :
    d.roof.u*(4*series (p*n) (fun i => mass q i 0)) ≤ d.roof.u*d.flat q p n := by
  have hh := sum_le_sum (s:=range n) fun i _ => flat_segment h g (p*i)
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,total_segments] at hh
  rw [flat,sumN_eq,Nat.cast_sum]
  exact hh
theorem Pitch.diag_segment (h : d.good q p n = true) (g : Grid (mass q)) (l : ℕ) :
    4*segment (fun i => mass q i (d.stop i)) l p ≤
      diagUnits q p l (if d.stop (l+p)=0 then 0 else d.stop l-1) (d.stop (l+p)-1) := by
  obtain ⟨ht,hp,_,_,_⟩ := of_decide_eq_true h
  have hl : d.stop (l+p)-1 ≤ if d.stop (l+p)=0 then 0 else d.stop l-1 := by
    have he := d.stop_anti (Nat.le_add_right l p)
    split <;> omega
  have hh := diagonal_segment (L:=d.stop) (l:=l) g (by omega : 0 < p) hl
    (fun k _ hk => chord ht l hk)
  rw [diagUnits]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 2 ≤ p by omega),Nat.cast_ofNat]
  exact hh
theorem Pitch.diag_sum (h : d.good q p n = true) (g : Grid (mass q)) :
    4*series (p*n) (fun i => mass q i (d.stop i)) ≤ d.diag q p n := by
  rw [diag,sumN_eq,Nat.cast_sum,← total_segments,Finset.mul_sum]
  exact sum_le_sum fun i _ => diag_segment h g (p*i)
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisMean -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem nat_sub_up (a b : ℕ) : (a:ℚ)-b ≤ ((a-b:ℕ):ℚ) := by
  rcases le_total a b with h|h
  · exact (sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)
  rw [Nat.cast_sub h]
theorem Pitch.mean_bound (h : d.good q p n = true) (g : Grid (mass q)) :
    4*mean (mass q) d.roof.value (p*n) ≤ d.units q p n := by
  have hm := (stable h).to_ledger (d.stops _) (placed h g)
  have hi := flat_sum h g
  have hj := mul_le_mul_of_nonneg_left (diag_sum h g)
    (show (0:ℚ) ≤ d.z*(d.y:ℚ) by positivity)
  unfold units
  apply le_trans _ (nat_sub_up _ _)
  refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℚ) ≤ 4)).trans ?_
  rw [ledger,first_mass,first_full,first_column]
  unfold wall
  simp only [roof,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hi ⊢
  linarith only [hi,hj]
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisLine -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
def Cue.origin (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  2*capE lo*((u.slope hi+u.α)*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))
def Cue.horiz (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  2*capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2)+2*u.β*r.y)
def Cue.vert (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  2*capE lo*((u.slope hi+u.α)*(2*r.x-r.y)+2*u.β)
def Cue.bend (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2-r.x)+u.β*(2*r.y-1))
theorem area_width {x y : ℕ} (hy : 0 < y) (hxy : y ≤ x) : y^2+x ≤ 2*x*y := by
  nlinarith only [Nat.mul_le_mul_right y hxy,Nat.mul_le_mul_left x hy]
theorem Cue.line (u : Cue) (lo hi a b i j τ : ℕ) (hy : 0 < r.y) (hxy : r.y ≤ r.x) :
    (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ =
      u.origin r lo hi + ((denRoof:ℚ)-u.horiz r lo hi)*i +
      ((denRoof:ℚ)-u.vert r lo hi)*j + 2*u.bend r lo hi*((τ:ℚ)-j) := by
  have h₀ := area_width hy hxy
  have h₁ : r.y^2 ≤ 2*r.x*r.y := by omega
  have h₂ : r.x ≤ 2*r.x*r.y-r.y^2 := by omega
  have h₃ : r.y ≤ 2*r.x := by omega
  have h₄ : 1 ≤ 2*r.y := by omega
  unfold origin horiz vert bend denRoof
  simp only [tangent,envelope,box,rat,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h₁,
    Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub hxy,Nat.cast_one,Nat.cast_ofNat]
  have hs : (scale12:ℚ) ≠ 0 := by norm_num [scale12]
  field_simp
  ring
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisRise -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
/- A vertical polynomial of degree τ has root multiplicity j ≤ τ.
The two nonnegative lengths j and τ-j pay the two slopes separately. -/
theorem pitch_rise (a b c z y i j τ : ℕ) (hj : j ≤ τ) :
    let v := max (denRoof-c) (2*z)
    let d : Pitch := ⟨a,b,v,1,0,y⟩
    (a:ℚ)+((denRoof:ℚ)-b)*i+((denRoof:ℚ)-c)*j+(2*(z:ℚ))*((τ:ℚ)-j)
       ≤ d.roof.value i τ := by
  intro v d
  have ha : (denRoof:ℚ)-c ≤ v :=
    (nat_sub_up _ _).trans (by exact_mod_cast (le_max_left (denRoof-c) (2*z)))
  have hb : 2*(z:ℚ) ≤ v := by exact_mod_cast (le_max_right (denRoof-c) (2*z))
  have hc : (j:ℚ) ≤ τ := by exact_mod_cast hj
  have htail : 0 ≤ d.roof.tail i τ := le_max_left ..
  have hv : ((denRoof:ℚ)-c)*j+2*(z:ℚ)*((τ:ℚ)-j) ≤ v*(τ:ℚ) := by
    linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℚ) j),
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)]
  change _ ≤ (a:ℚ)+((denRoof:ℚ)-b)*i+(v:ℚ)*τ+d.roof.tail i τ
  linarith only [hv,htail]
theorem Cue.rise (u : Cue) (lo hi a b i j τ : ℕ) (hj : j ≤ τ) (hy : 0 < r.y) (hxy : r.y ≤ r.x) :
    (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ ≤
      (u.pitch r lo hi).roof.value i τ := by
  rw [u.line lo hi a b i j τ hy hxy]
  exact pitch_rise (u.origin r lo hi) (u.horiz r lo hi) (u.vert r lo hi)
    (u.bend r lo hi) r.y i j τ hj
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisDensity -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem density_compare {A B c w : ℕ} (hl : 0 < lo) (ha : 0 < A) (hb : 0 < B)
    (hc : costCheck lo A B c w = true) :
    3*(c:ℚ) < 4*denRoof*88021*(w:ℚ)*density lo A B := by
  have hx := Nat.cast_lt (α:=ℚ) |>.mpr (of_decide_eq_true hc)
  push_cast at hx
  unfold density
  have hl' : 0 < (lo:ℚ) := by exact_mod_cast hl
  have ha' : 0 < (A:ℚ) := by exact_mod_cast ha
  have hb' : 0 < (B:ℚ) := by exact_mod_cast hb
  have hp : 0 < (band.start:ℚ) := by exact_mod_cast (show 0 < band.start by have := band.low;omega)
  field_simp
  linarith only [hx]
theorem density_mono {A B : ℕ} (_hl : 0 < lo) (ha : 0 < A) (hb : 0 < B)
    (_hh : lo ≤ h) (ha' : A ≤ a) (hb' : B ≤ b) : density lo A B ≤ density h a b := by
  unfold density
  gcongr
theorem denRoof_pos : 0 < (denRoof:ℚ) := by norm_num [denRoof,scale12]
theorem Pitch.deficit {a b : ℕ}
    (he : d.good q p n = true) (hg : Grid (mass q))
    (hl : 0 < lo) (ha : 0 < a) (hb : 0 < b)
    (hc : costCheck lo a b (d.units q p n) (wall q) = true)
    (htt : lo ≤ h) (ha' : a ≤ q.a*q.A) (hb' : b ≤ q.b*q.B) :
    mean (mass q) (fun i j => (3*h:ℚ)/denRoof*d.roof.value i j) (p*n) <
      density h (q.a*q.A) (q.b*q.B)*h*88021*wall q := by
  have hh := density_compare hl ha hb hc
  have hm := d.mean_bound he hg
  have ht := density_mono hl ha hb htt ha' hb'
  have hw := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (4:ℚ)*denRoof*88021*wall q by positivity)
  have hf : 3*mean (mass q) d.roof.value (p*n) <
      (denRoof:ℚ)*88021*wall q*density h (q.a*q.A) (q.b*q.B) := by
    linarith only [hh,hm,hw]
  rw [mean_mul,div_mul_eq_mul_div]
  apply (div_lt_iff₀ denRoof_pos).mpr
  linarith only [mul_lt_mul_of_pos_left hf (show 0 < (h:ℚ) by exact_mod_cast hl.trans_le htt)]
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialFilter -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
variable {m W : Form} {k : ℕ}
theorem Law.paid_step (p : Law F J N D G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B) 0 0)
    (hg : Grid (mass (tray F A B))) (hw : Monotone (W i))
    (ho : ∀ Q ∈ successive U F i, ¬F ∣ Q → (n+1:ℚ) ≤ W i ((vertical F Q).natDegree)) :
    6*((finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1))) ≤
      paid (mass (tray F A B)) W n i * planeA F * planeB F := by
  obtain ⟨k,hk,hg'⟩ : ∃ k, (k = 14447 ∨ (n+1:ℚ) ≤ W i k) ∧
      ∀ Q ∈ successive U F i, ¬F ∣ Q → k ≤ (vertical F Q).natDegree := by
    by_cases hx : ∃ k, (n+1:ℚ) ≤ W i k
    · exact ⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn => Nat.find_min' hx (ho Q hQ hn)⟩
    exact ⟨14447,Or.inl rfl,fun Q hQ hn => (hx ⟨_,ho Q hQ hn⟩).elim⟩
  let q := tray F A B
  have hh : 6*((finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1))) ≤
      6*(finrank Ω (bin q i k):ℚ)-6*(finrank Ω (bin q (i+1) k):ℚ) := by
    have h := Nat.cast_le (α:=ℚ) |>.mpr (p.success_rank l hu hg')
    rw [Nat.cast_add,Nat.cast_add] at h
    change _ ≤ 6*(finrank Ω (bin (tray F A B) i k):ℚ)-6*(finrank Ω (bin (tray F A B) (i+1) k):ℚ)
    linarith only [h]
  rw [mass_six,mass_six,← sub_mul,← sub_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (paid_le hg hw hk) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
theorem Law.paid_all (p : Law F J N D G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B) 0 0)
    (hg : Grid (mass (tray F A B))) (hw : ∀ i < k, Monotone (W i))
    (ht : mass (tray F A B) k 0 = 0)
    (ho : ∀ i < k, ∀ Q ∈ successive U F i, ¬F ∣ Q → (n+1:ℚ) ≤ W i ((vertical F Q).natDegree)) :
    6*(finrank Ω U:ℚ) ≤ (∑ i ∈ range k, paid (mass (tray F A B)) W n i) * planeA F * planeB F := by
  have hr := sum_le_sum (s:=range k) (fun i hi => Law.paid_step p l hu hg
    (hw i (mem_range.mp hi)) (ho i (mem_range.mp hi)))
  have h₁ := mass_six (tray F A B) k 0
  rw [ht,zero_mul,zero_mul] at h₁
  have hn := Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (success_le l hu k))
  have hz : (finrank Ω (successive U F k):ℚ) = 0 :=
    le_antisymm (by linarith only [h₁,hn]) (Nat.cast_nonneg _)
  let f (j : ℕ) := (finrank Ω (successive U F j):ℚ)
  have hb := sum_backward f 0 k
  have hzx27 : f k = 0 := hz
  have hf : f 0 = (finrank Ω U : ℚ) := by unfold f; rw [success_zero]
  simp only [zero_add,hzx27,hf,sub_zero] at hb
  rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_mul] at hr
  rw [← hb]
  exact hr
theorem Law.integrate (p : Law F J N D G) (l : PlaneLaw P F d)
    (ha : 0 < planeA F) (hb : 0 < planeB F) {V : ℕ → System}
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (hw : ∀ i < k, Monotone (W i)) (hw' : ∀ i < k, ∀ j, 0 ≤ W i j)
    (ht : mass (tray F A B) k 0 = 0)
    (ho : ∀ n, ∀ i < k, ∀ Q ∈ successive (V n) F i, ¬F ∣ Q →
      (n+1:ℚ) ≤ W i ((vertical F Q).natDegree)) (t : ℕ) :
    6*(∑ n ∈ range t, (finrank Ω (V n):ℚ)) ≤ mean (mass (tray F A B)) W k * planeA F * planeB F := by
  have hg := mass_grid (A:=A) (B:=B) l ha hb
  rw [Finset.mul_sum]
  refine (sum_le_sum (s:=range t) (fun n _ => Law.paid_all p l (hu n) hg hw ht (ho n))).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (payments hg hw') (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisVolume -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem layer_bin (ha : 0 < q.a*q.A) (hb : 0 < q.b*q.B) (n : ℕ) :
    liftSpace g s t h (q.a*q.A) (q.b*q.B) n ≤ bin q 0 0 := by
  intro Q hQ
  apply mem_bin.mpr
  intro e he
  have hb' := sections_le slots ![q.a*q.A-1,q.b*q.B-1] (marks5 g s t)
    (loadWeights (band.tip+h) (3*h)) (n+1) hQ
  rw [boxSpace,MvPolynomial.mem_restrictSupport_iff] at hb'
  obtain ⟨hx,hy,hs⟩ := hb' he
  have hs₀ : e 3 ≤ q.a*q.A-1 := hs 0
  have hs₁ : e 4 ≤ q.b*q.B-1 := hs 1
  simp only [allowed,Nat.mul_zero,Nat.add_zero]
  exact ⟨hx,hy,by omega,by omega⟩
def layerRank (g : Decoders) (s : K) (t : Finset K) (h : ℕ) (q : Tray) :=
  ∑ n ∈ range (Atlas71.Physical.Mixed.altitude 64485 88021 28892 (h+band.shift)), (finrank Ω (liftSpace g s t h (q.a*q.A) (q.b*q.B) n):ℚ)
theorem layer_lower (sp : SupplyPrice7101) (pk : Site g s t h) (hl : 910 ≤ h) (hh : h ≤ 5460)
    (ha : 0 < q.a*q.A) (ha' : q.a*q.A < p7000)
    (hb : 0 < q.b*q.B) (hb' : q.b*q.B < p7000) :
    density h (q.a*q.A) (q.b*q.B)*h*88021*wall q*q.a*q.b ≤ 6*layerRank g s t h q := by
  have he := sp pk hl hh ha ha' hb hb'
  change density h (q.a*q.A) (q.b*q.B)*(h*88021)*(((q.a*q.A:ℕ):ℚ)*((q.b*q.B:ℕ):ℚ)*15356474362984)
    ≤ layerRank g s t h q at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℚ) ≤ 6))
  unfold wall
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  ring
def load (d : Pitch) (h : ℕ) : Form := fun i j => (3*h:ℚ)/denRoof*d.roof.value i j
theorem Law.layer_upper (p : Law F J N D G) (l : PlaneLaw P F 1)
    (ha : 0 < planeA F) (hb : 0 < planeB F) (hA : 0 < A) (hB : 0 < B)
    (hd : d.good (tray F A B) u.step u.num = true)
    (hu : ∀ n i, ∀ Q ∈ successive (liftSpace g s t h (planeA F*A) (planeB F*B) n) F i,
       ¬ F ∣ Q → (n+1:ℚ) ≤ load d h i ((vertical F Q).natDegree)) :
    6*layerRank g s t h (tray F A B) ≤
      mean (mass (tray F A B)) (load d h) (u.step*u.num) * planeA F * planeB F := by
  have he := Pitch.stable hd
  have hh := Pitch.placed hd (mass_grid l ha hb)
  have hn : (0:ℚ) ≤ (3*h:ℚ)/denRoof := div_nonneg (by positivity) denRoof_pos.le
  exact Law.integrate p l ha hb (layer_bin (q:=tray F A B) (Nat.mul_pos ha hA) (Nat.mul_pos hb hB))
    (fun i _ j k hj => mul_le_mul_of_nonneg_left (he.mono i hj) hn)
    (fun i hi j => mul_nonneg hn (he.nonneg hi.le j))
    (hh.right _ 0 le_rfl) (fun n i _ => hu n i) (Atlas71.Physical.Mixed.altitude 64485 88021 28892 (h+band.shift))
end Iris71.Geo.Radial.Sea
end
end


set_option autoImplicit false
set_option linter.unusedSectionVars false
/- IrisAxisRegular -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem Cue.ceiling (u : Cue) (lo hi h i j τ a b : ℕ) (hj : j ≤ τ)
    (hy : 0 < r.y) (hxy : r.y ≤ r.x) :
    (3*h:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ ≤
      load (u.pitch r lo hi) h i τ := by
  rw [load,div_mul_eq_mul_div]
  apply (le_div_iff₀ denRoof_pos).mpr
  rw [mul_assoc,mul_comm _ (denRoof:ℚ)]
  exact mul_le_mul_of_nonneg_left (u.rise lo hi a b i j τ hj hy hxy) (by positivity)
theorem Cue.regular (op : OrderPrice) (sp : SupplyPrice7101) (pk : Site g s t h)
    (ht : Γ ⊆ t) (hl : lo ≤ h) (hh : h ≤ hi)
    (l : PlaneLaw P F 1) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = r.x) (hy : planeY F = r.y)
    (hc : Covered r (planeA F) (planeB F)) (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (ok : u.test r lo hi = true) (he : Coherent u r lo hi) :
    (Γ.card:ℚ) ≤ (u.tangent lo hi).μ*p7000*planeB F := by
  by_contra! hbig
  obtain ⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩ := he
  obtain ⟨fit,ha',_⟩ := coh _ _ _ hc hl hh
  simp only [test,Bool.and_eq_true] at ok
  obtain ⟨⟨_,hgood⟩,hcost⟩ := ok
  let q := tray F u.A u.B
  let d := u.pitch r lo hi
  have ha := h₂.trans_le hc.1
  have hb := h₃.trans_le hc.2.2.1
  have eq : q = u.box r (planeA F) (planeB F) := by simp only [q,box,tray,hx,hy]
  have hg : d.good q u.step u.num = true := eq.symm ▸
    (show d.good (u.box r (planeA F) (planeB F)) u.step u.num = true from hgood)
  have hv : costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q) = true := by
    rw [eq];exact hcost
  have hl' := h₀.trans hl
  have hh' := hh.trans h₁
  have hr := d.deficit hg (mass_grid l ha hb) (by omega : 0 < lo)
    (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB) hv hl
    (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
  have hw := layer_lower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
  have ht' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hr
    (show 0 < (planeA F:ℚ) by exact_mod_cast ha)) (show 0 < (planeB F:ℚ) by exact_mod_cast hb)
  refine ht'.not_ge (hw.trans (Law.layer_upper p l ha hb hA hB hg ?_))
  intro n i Q hQ hd
  have fit' : Fits (u.tangent lo hi) (tray F u.A u.B) h := by change Fits _ q _;rw [eq];exact fit
  have hx' := op pk hl' hh' ht l gr p fit' hs hbig hQ hd
  change (n+1:ℚ) ≤ (3*h:ℚ)*envelope (u.tangent lo hi) q i _ _ at hx'
  rw [eq] at hx'
  exact hx'.trans (u.ceiling lo hi h i _ _ _ _ (p.root_degree hd) hy₀ hxy)
end Iris71.Geo.Radial.Sea
end
end

/- AtlasCueBounds71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
theorem scale_pos : 0 < (scale12:ℚ) := by norm_num [scale12]
theorem capL_pos (hi : ℕ) : 0 < rat scale12 (capL hi) :=
  div_pos (by unfold capL; positivity) scale_pos
theorem capL_bound (hh : h ≤ hi) :
    (9950+band.shift+h:ℚ) ≤ rat scale12 (capL hi) * ((129/1000)*p7000) := by
  have hp : 0 < 129*p7000 := by decide
  have hn : (9950+band.shift+h)*1000*scale12 ≤ (129*p7000)*capL hi :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hh _))).trans
      (Nat.lt_mul_div_succ _ hp).le
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hn
  push_cast at ht
  unfold rat
  have hs := scale_pos
  field_simp
  norm_num [p7000]
  linarith only [ht]
theorem capE_bound (hl : 910 ≤ lo) (hm : lo ≤ h) :
    (band.tip+h:ℚ) ≤ rat scale12 (capE lo) * (3*h) := by
  have hp : 0 < 3*lo := by omega
  have hn : (band.tip+lo)*scale12 ≤ (3*lo)*capE lo := (Nat.lt_mul_div_succ _ hp).le
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hn
  push_cast at ht
  have hs := scale_pos
  have he : (lo:ℚ) ≤ h := by exact_mod_cast hm
  have hl₀ : (0:ℚ) < lo := by exact_mod_cast (show 0 < lo by omega)
  unfold rat
  field_simp
  apply le_of_mul_le_mul_left _ hl₀
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℚ) h),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) band.tip)) hs.le]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasCueFit71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
theorem Cue.as_fit (hb : u.basic r lo hi = true) (hc : u.cubic hi = true)
    (hx : Covered r a b) (hl : lo ≤ h) (hh : h ≤ hi) :
    Fits (u.tangent lo hi) (u.box r a b) h := by
  obtain ⟨hlo,_,_,_,ha,hb,hA,hB,hu,_,hf,hs⟩ := of_decide_eq_true hb
  obtain ⟨hp,hsq,hline,hbase,hdisc,hpole⟩ := of_decide_eq_true hc
  obtain ⟨ha',ha'',hb',hb''⟩ := hx
  have hd := scale_pos
  have hm := Nat.cast_le (α:=ℚ) |>.mpr hp
  have h₂ := Nat.cast_le (α:=ℚ) |>.mpr hsq
  have h₁ := Nat.cast_le (α:=ℚ) |>.mpr hline
  have h₀ := Nat.cast_le (α:=ℚ) |>.mpr hbase
  have hdisc' := Nat.cast_le (α:=ℚ) |>.mpr hdisc
  have hpole' := Nat.cast_le (α:=ℚ) |>.mpr hpole
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hp] at hm h₂ h₁ h₀ hdisc' hpole'
  have hpos : 0 < rat scale12 (u.slope hi) := by
    exact capL_pos hi
  refine ⟨ha.trans_le ha',hb.trans_le hb',hA,hB,
    (Nat.mul_le_mul_right _ ha'').trans_lt hf,(Nat.mul_le_mul_right _ hb'').trans_lt hs,
    hpos,?_,capE_bound hlo hl,rat_nonneg ..,?_,rat_nonneg ..,rat_nonneg ..,
    ?_,?_,?_,?_,?_,?_⟩
  · exact capL_bound hh
  · exact div_pos (by exact_mod_cast hu : (0:ℚ) < u.β) hd
  · dsimp only [Cue.tangent,rat]
    field_simp
    linarith only [hm]
  · dsimp only [Cue.tangent,rat]
    have hpp : 0 < (p7000:ℚ) := by norm_num [p7000]
    field_simp
    rw [show (p7000:ℚ) = 2130706433 by norm_num [p7000]]
    linarith only [h₂]
  · dsimp only [Cue.tangent,rat]
    field_simp
    linarith only [h₁]
  · dsimp only [Cue.tangent,rat]
    field_simp
    linarith only [h₀]
  · dsimp only [Cue.tangent,rat]
    field_simp
    linarith only [hdisc']
  · dsimp only [Cue.tangent,rat]
    have hpp : 0 < (p7000:ℚ) := by norm_num [p7000]
    field_simp
    rw [show (p7000:ℚ) = 2130706433 by norm_num [p7000]]
    linarith only [hpole']
end Iris71.Geo.Radial.Sea
end
end

/- AtlasCueFee71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
theorem scaled_fee {S L d k m n : ℕ} (h : L*d < S)
    (ht : ((4*S^2+5*S*(S-L*d))*d+(S-L*d)^2)*k + (d+m)*(S-L*d)^2 ≤
      n*10000000*(S-L*d)^2) :
    rat S L*d < 1 ∧
    (m:ℚ)+((cost (rat S L*d)*d+1)*k+d) ≤ Dual.val n*Census.scale := by
  have hs : 0 < (S:ℚ) := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have hl : (L:ℚ)*d < S := by exact_mod_cast h
  have hv := sub_pos.mpr hl
  have hr : 1-rat S L*d = (S-L*(d:ℚ))/S := by unfold rat;field_simp
  have hc : cost (rat S L*d)*(S-L*(d:ℚ))^2 ≤ 4*(S:ℚ)^2+5*S*(S-L*(d:ℚ)) := by
    have hi : 0 ≤ rat S L*d := mul_nonneg (rat_nonneg ..) (Nat.cast_nonneg _)
    have hj : rat S L*d < 1 := sub_pos.mp (hr.symm ▸ (div_pos hv hs))
    have hk := cost_legacy hi hj
    rw [hr] at hk
    field_simp at hk
    linarith only [hk]
  have ht' := Nat.cast_le (α:=ℚ) |>.mpr ht
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h.le,Nat.cast_ofNat] at ht'
  have hn : Dual.val n*Census.scale = (n:ℚ)*10000000 := by
    unfold Dual.val Dual.unit rat Census.scale
    push_cast
    ring
  refine ⟨sub_pos.mp (hr.symm ▸ (div_pos hv hs)),?_⟩
  rw [hn]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
  linarith only [ht',mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) d)) (Nat.cast_nonneg (α:=ℚ) k)]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasCueCoherent71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
theorem coherent (h : u.pre r lo hi = true) : Coherent u r lo hi := by
  simp only [Cue.pre,Bool.and_eq_true] at h
  obtain ⟨⟨hd,hc⟩,hf⟩ := h
  obtain ⟨hl,hh,hy,hxy,ha,hb,hA,hB,_,hs,_,_⟩ := of_decide_eq_true hd
  refine ⟨hl,hh,hy,hxy,ha,hb,hA,hB,?_⟩
  intro a b h h₁ h₂ h₃
  have fit := Cue.as_fit hd hc h₁ h₂ h₃
  obtain ⟨_,ha',_,hb'⟩ := h₁
  have hU : u.A ≤ r.y*u.A+28892+(2*r.y-1)*14446 :=
    (Nat.le_mul_of_pos_left _ hy).trans (by omega)
  refine ⟨fit,(Nat.mul_le_mul_left a hU).trans_lt fit.first,
    (Nat.mul_le_mul_left _ ha').trans_lt hs,?_⟩
  obtain ⟨hc₀,hcost⟩ := of_decide_eq_true hf
  obtain ⟨hr,ht⟩ := scaled_fee hc₀ hcost
  have hm : (u.μ:ℚ)*p7000*b ≤ ↑(u.μ*p7000*r.bh) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb') (by positivity)
  have hk : (badHeight r.y a b:ℚ) ≤ badHeight r.y r.ah r.bh :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add ha' (Nat.mul_le_mul_left _ hb')))
  have hu := cost_pos hr
  refine ⟨hr,le_trans (add_le_add hm (add_le_add (mul_le_mul_of_nonneg_left hk ?_) le_rfl)) ht⟩
  exact add_nonneg (mul_nonneg hu.le (Nat.cast_nonneg _)) zero_le_one
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisTicketProof -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem Cue.valid (op : OrderPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : u.test r lo hi = true) : r.validSea lo hi := by
  intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
  have hpre := ok
  simp only [Cue.test,Bool.and_eq_true] at hpre
  have he := coherent hpre.1.1
  have hc : Covered r (planeA F) (planeB F) := ⟨ha,ha',hb,hb'⟩
  obtain ⟨G,p⟩ := make_law l gr (he.2.2.1.trans_eq hy.symm)
  let test (z : K) : Prop := Regular F (jetH H) (botH H) (point g s z)
  let reg := Γ.filter test
  let bad := Γ.filter fun z => ¬test z
  have hr : reg ⊆ Γ := Finset.filter_subset ..
  have hb₁ : bad ⊆ Γ := Finset.filter_subset ..
  have hh₀ := regular op sp pk (hr.trans ht) hl hh l gr p hx hy hc
    (fun z h => (mem_filter.mp h).2) ok he
  obtain ⟨lo₀,hi₀,_,_,_,_,_,_,he'⟩ := he
  obtain ⟨fit,_,hsa,hd,hpay⟩ := he' _ _ _ hc hl hh
  rw [← hy] at hsa
  rw [← hx,← hy] at hd hpay
  have hh₁ := bp pk (lo₀.trans hl) (hh.trans hi₀) (hb₁.trans ht) l gr p light
    (fun z h => hz z (hb₁ h)) (fun z h => (mem_filter.mp h).2) hsa (capL_bound hh) hd
  have hm : (reg.card:ℚ)+bad.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not test
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < Census.scale by norm_num [Census.scale])
  exact hn.trans (hm.symm.trans_le ((add_le_add hh₀ hh₁).trans hpay))
theorem easy_scale {N : ℚ} {k : ℕ} (h : N*Census.scale ≤ k) (hr : k ≤ r.rate*10000000) :
    N ≤ Dual.val r.rate := by
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hr
  norm_num [Census.scale,Dual.val,Dual.unit,rat] at h ht ⊢
  linarith only [h,ht]
theorem easy_valid (h : easyCheck lo r = true) : r.validSea lo hi := by
  intro P F H g s t Γ h₁ N _ _ _ _ _ _ _ _ hx hy _ _ _ hb _ hn hm h₄ h₃
  simp only [easyCheck,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|⟨h₁,h₂,h₃',hc⟩)|⟨h₁,h₂,hc⟩
  · apply hn.trans
    unfold Dual.val Dual.unit rat
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast h
  · exact easy_scale hm ((h₄ (hx.trans h₁) (hy.trans h₂) (hb.trans h₃')).trans
      ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _)).trans hc))
  have h' := h₃ (h₁.trans_eq hy.symm) (by rwa [hx,hy])
  rw [hx,hy] at h'
  exact easy_scale hm (h'.trans ((small_mono _ _ _ hb).trans hc))
end Iris71.Geo.Radial.Sea
end
end


/- Filter the two final coordinate degrees jointly.  In the normal coefficient
of order j only vertical coefficients numbered j and above can contribute. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a b u w : K} {f g : K[X]} {i j n : ℕ}

theorem trim_high (hf : ∀ k, j ≤ k → ((Polynomial.X-C u)^j*g).coeff k ∈ V)
    (hn : g.natDegree ≤ n) (hb : b ∈ V) (hb' : b*u ∈ V) :
    b^n*g.eval u ∈ V := by
  let p := (Polynomial.X-C u)^j*g
  have hh : Within V ((Polynomial.X-C u)^0*hasseDeriv j p) := by
    rw [pow_zero,one_mul]
    intro k
    rw [hasseDeriv_coeff]
    exact mul_mem (natCast_mem V _) (hf _ (Nat.le_add_left _ _))
  have hd : (hasseDeriv j p).natDegree ≤ 0+n := by
    refine (natDegree_hasseDeriv_le p j).trans ?_
    have hz : p.natDegree ≤ j+n := by
      exact (natDegree_mul_le).trans (Nat.add_le_add (by rw [natDegree_pow,natDegree_X_sub_C,mul_one]) hn)
    omega
  have hv := trim hh hd hb hb'
  have he : (hasseDeriv j p).eval u = g.eval u := by
    rw [← taylor_coeff]
    unfold p
    rw [taylor_mul,taylor_pow,taylor_X_sub_C,show j = 0+j by omega]
    simpa only [zero_add,coeff_zero_eq_eval_zero,taylor_eval,zero_add] using
      coeff_X_pow_mul (taylor u g) j 0
  rwa [he] at hv

theorem shrink_high (ha : a ≠ 0)
    (hf : ∀ k, j ≤ k → (C w*shrink a ((Polynomial.X-C u)^j*g)).coeff k ∈ V)
    (hn : g.natDegree ≤ n) (hb : b ∈ V) (hb' : b*(a*u) ∈ V) :
    b^n*(w*a⁻¹^j*g.eval u) ∈ V := by
  let r := C (w*a⁻¹^j)*shrink a g
  have hr : r.natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans ((shrink_natDegree a g).trans hn)
  have he : ∀ k, j ≤ k → ((Polynomial.X-C (a*u))^j*r).coeff k ∈ V := by
    rw [map_mul,map_pow,shrink_linear ha,mul_pow,←C_pow] at hf
    unfold r
    rw [map_mul C w (a⁻¹^j),show (Polynomial.X-C (a*u))^j*
      (C w * C (a⁻¹^j) * shrink a g) = C w *
      (C (a⁻¹^j)*(Polynomial.X-C (a*u))^j*shrink a g) from by ring]
    exact hf
  have hx := trim_high he hr hb hb'
  unfold r at hx
  rwa [eval_mul,eval_C,shrink_eval ha] at hx
end Iris71.Gauss
end
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71.Multi Gauss
open Polynomial (C)
open scoped Classical
variable {F Q : R} {d w a b i j : ℕ}
def Higher (F : R) (d w a b j : ℕ) : Prop :=
  ∀ e ∈ F.support, j ≤ e 2 → e 0 + e 1 + e 2 ≤ d ∧ e 1 + 2*e 2 ≤ w ∧ e 3 ≤ a ∧ e 4 ≤ b
theorem Higher.unpackW (h : Higher F d w a b j) (hi : j ≤ i) :
    Dims ((unpack 2 F).coeff i) (d-i) (w-2*i) a b := by
  intro e he
  obtain ⟨g,hg,rfl,rfl⟩ := unpack_support he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h g hg hi
  simp only [Finsupp.erase_same,Finsupp.erase_ne (by decide : (0 : Fin 5) ≠ 2),
    Finsupp.erase_ne (by decide : (1 : Fin 5) ≠ 2),Finsupp.erase_ne (by decide : (3 : Fin 5) ≠ 2),
    Finsupp.erase_ne (by decide : (4 : Fin 5) ≠ 2)]
  exact ⟨by omega,by omega,h₃,h₄⟩

variable {L : Type} [Field L] [Algebra Ω L] {χ : Scalar →ₐ[Ω] L} {V : ValuationSubring L}
variable {α : Fin 3 → L} {q : L} {τ : Root F →ₐ[Ω] L}
theorem Higher.scale (h : Higher Q d w a b j) (hc : Scale χ V α)
    (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c)
    (hq : Normal V (α 0*τ (AdjoinRoot.root (plane F))) q) :
    ∀ i, j ≤ i → (C (Gauss.cost α a b d * q^w) *
      shrink (α 0*q^2) ((vertical F Q).map τ.toRingHom)).coeff i ∈ V := by
  intro i hi
  rw [Polynomial.coeff_C_mul,shrink_coeff,Polynomial.coeff_map,vertical_coeff]
  by_cases he : (unpack 2 Q).coeff i = 0
  · rw [he,map_zero,map_zero,zero_mul,mul_zero];exact V.zero_mem
  obtain ⟨e,he'⟩ := MvPolynomial.support_nonempty.mpr he
  obtain ⟨g,hg,hgi,_⟩ := unpack_support he'
  obtain ⟨h₀,h₁,_⟩ := h g hg (by omega)
  rw [mul_comm (τ.toRingHom _),←mul_assoc,
    rescale_cost (hc.nonzero 0) hq.nonzero (by omega) (by omega)]
  exact (h.unpackW hi).atRoot hc ht hq

variable {G : Root F} {Q' : Polynomial (Root F)} {D N : R} {x y r A B : ℕ}
theorem Balance.cap_high (p : Balance F N D x y a b G) (h : Higher Q d w A B j)
    (hf : vertical F Q = (Polynomial.X-C G)^j*Q') (hi : j ≤ d) (hj : 2*j ≤ w)
    (hn : Q'.natDegree ≤ r) :
    RootCap (plane F) (residue F D ^ r * Q'.eval G)
      (A+a*r) (B+b*r) (d-j+(x-1)*r) (w-2*j+(y-1)*r) := by
  intro L _ _ χ V α hc τ ht q hq
  have hb := p.bottom.atRoot hc ht hq
  have hb' : (Gauss.cost α a b (x-1)*q^(y-1)*τ (residue F D)) *
      ((α 0*q^2)*τ G) ∈ V := by
    rw [scale_shift (p.positive.trans_le p.ordered) p.positive,←map_mul,p.equation,
      map_neg,mul_neg]
    exact neg_mem (p.top.atRoot hc ht hq)
  have he := h.scale hc ht hq
  rw [hf,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C] at he
  have hu := shrink_high (mul_ne_zero (hc.nonzero 0) (pow_ne_zero _ hq.nonzero))
    he (Polynomial.natDegree_map_le.trans hn) hb hb'
  rw [rescale_cost (hc.nonzero 0) hq.nonzero hi hj,
    Polynomial.eval_map_apply,scale_balance] at hu
  rw [map_mul,map_pow]
  exact hu

open MvPolynomial Koala73.Geometry Atlas71.Physical
variable {J : R} {k m n s u : ℕ}
theorem Law.high_sweep (p : Law F J N D G) (h : Dims Q d w A B)
    {Q₀ : R} {b : ℕ} (hh : Higher Q₀ d w A b j) (heq : vertical F Q₀ = vertical F Q) (hn : ¬F ∣ Q)
    (hsmall : w / 2 < p7000)
    (hj : (vertical F Q).rootMultiplicity G = j) (hu : s ≤ u)
    (hm : s*(i+j)+u*(m-1) < n) :
    ∃ f : MvPolynomial (Fin 3) Ω, f ≠ 0 ∧
      (∀ l, degreeOf l f ≤ verticalLimits (planeX F) (planeY F) (planeA F) (planeB F) d w A b j (vertical F Q).natDegree l) ∧
      ∀ z, Regular F J D z → WOrd (loadWeights u s) z (F^i*Q) n →
        f ∈ thick (basePoint z) m := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  have hv : vertical F Q ≠ 0 := fun h => hn (vertical_dvd p.prime p.free p.balance.positive h)
  have hd : degreeOf 2 Q ≤ d := MvPolynomial.degreeOf_le_iff.mpr fun e he => by
    have := (h e he).1
    omega
  have hk : (vertical F Q).natDegree ≤ min (w/2) d :=
    Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans (le_min h.bound hd))
  obtain ⟨q,hq,he,hq'⟩ := normal_coeff hv (le_refl _) hj
  have hr := Balance.cap_high p.balance hh (heq.trans hq) (by omega) (by omega)
    (show q.natDegree ≤ ((vertical F Q).natDegree-j) by omega)
  have hc := sweep_bound p.irred.ne_zero (plane_degree p.free) p.balance.ordered (plane_cap p.free) hr
  obtain ⟨f,hf,hd,ho⟩ := hc.eliminate (sweep_ne _ p.irred
    (mul_ne_zero (pow_ne_zero _ p.bottom_ne) he))
  refine ⟨f,hf,hd,?_⟩
  intro z hz hl
  exact ho _ _ (sweep_order p.irred.ne_zero (plane_cap p.free) hr
    (p.visit hz h.bound hq (by omega) (factorial_ne (by omega))
      (hz.order p.prime.ne_zero hu hl hm _) _))

end Iris71.Geo.Radial.Sea
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise

/-- Linear filtration in the vertical and final variables. -/
structure Tilt where
  v : ℕ
  s : ℕ
  c : ℚ
  h : ℚ
  scale : ℚ

namespace Tilt
variable {P : Ideal R} {d A B i j n k : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System} {w : Tilt} {x : ℚ}

def key (w : Tilt) (e : Vector5) := w.v*e 2 + w.s*e 4
def pay (w : Tilt) (i : ℕ) (e : Vector5) := w.c+w.h*i+w.scale*w.key e
def sublevel (w : Tilt) (q : Tray) (i : ℕ) (r : ℚ) : System :=
  restrictSupport Ω {e | allowed q i 0 e ∧ w.pay i e < r}

theorem mem_sublevel {r : ℚ} :
    Q ∈ w.sublevel q i r ↔ Q ∈ bin q i 0 ∧ ∀ e ∈ Q.support, w.pay i e < r := by
  rw [sublevel,mem_restrictSupport_iff,mem_bin]
  exact ⟨fun h => ⟨fun _ he => (h he).1, fun _ he => (h he).2⟩,fun h _ he => ⟨h.1 _ he,h.2 _ he⟩⟩
theorem sublevel_le (w : Tilt) (q : Tray) (i : ℕ) (r : ℚ) :
    w.sublevel q i r ≤ bin q i 0 := fun _ h => (mem_sublevel.mp h).1
instance (w : Tilt) (q : Tray) (i : ℕ) (r : ℚ) : Module.Finite Ω (w.sublevel q i r) :=
  Submodule.finiteDimensional_of_le (w.sublevel_le q i r)
theorem key_add (w : Tilt) (a b : Vector5) : w.key (a+b) = w.key a + w.key b := by
  simp only [key,Finsupp.add_apply];ring

theorem mul_sublevel (l : PlaneLaw P F d) (sc : 0 ≤ w.scale)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x) {r : ℚ} :
    F*Q ∈ w.sublevel (tray F A B) i r →
      Q ∈ w.sublevel (tray F A B) (i+1) (r+x) := by
  intro h
  rw [mem_sublevel] at h ⊢
  refine ⟨(mul_bin l).mp h.1,?_⟩
  intro e he
  have hQ := support_nonempty.mp (show Q.support.Nonempty from ⟨e,he⟩)
  have hu : w.s*planeB F ≤ F.support.sup w.key := by
    obtain ⟨a,ha,heq⟩ := exists_mem_eq_sup _ (support_nonempty.mpr l.prime.ne_zero) (fun e : Vector5 => e 4)
    unfold planeB
    rw [degreeOf_eq_sup,heq]
    exact (Nat.le_add_left _ _).trans (le_sup (f:=w.key) ha)
  obtain ⟨a,ha,heq⟩ := exists_mem_eq_sup _ (support_nonempty.mpr (mul_ne_zero l.prime.ne_zero hQ)) w.key
  rw [sup_weight_mul_field _ w.key_add l.prime.ne_zero hQ] at heq
  have h₂ : w.s*planeB F+w.key e ≤ w.key a :=
    (Nat.add_le_add hu (le_sup he)).trans_eq heq
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr h₂) sc
  have hx := h.2 a ha
  unfold pay at hx ⊢
  rw [Nat.cast_add] at h₃
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hs,hx,h₃]

def excludes (w : Tilt) (F : R) (U : System) (q : Tray) (i n : ℕ) :=
  ∀ Q ∈ successive U F i, ¬ F ∣ Q →
    ∀ Q₀ ∈ bin q i 0, vertical F Q₀ = vertical F Q →
      ∃ e ∈ Q₀.support, (n+1:ℚ) ≤ w.pay i e

theorem rank_step (l : PlaneLaw P F d) (sc : 0 ≤ w.scale)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x)
    (hu : U ≤ bin (tray F A B) 0 0)
    (ho : w.excludes F U (tray F A B) i n) :
    finrank Ω (successive U F i) + finrank Ω (w.sublevel (tray F A B) i (n+1)) +
        finrank Ω (bin (tray F A B) (i+1) 0) ≤
      finrank Ω (successive U F (i+1)) + finrank Ω (bin (tray F A B) i 0) +
        finrank Ω (w.sublevel (tray F A B) (i+1) (n+1+x)) := by
  let q := tray F A B
  let T := w.sublevel q i (n+1)
  let V := bin q (i+1) 0
  let L := T ⊔ times F V
  have hu₀ := Submodule.finiteDimensional_of_le (success_le l hu i)
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have a : L ⊔ successive U F i ≤ bin q i 0 := by
    refine sup_le (sup_le (sublevel_le ..) ?_) (success_le l hu i)
    rintro _ ⟨Q,hQ,rfl⟩
    exact (mul_bin l).mpr hQ
  have b : L ⊓ successive U F i ≤ times F (successive U F (i+1)) := by
    rintro Q ⟨h,hQ⟩
    by_cases hd : F ∣ Q
    · obtain ⟨Z₀,rfl⟩ := hd
      exact ⟨_,success_step.mpr hQ,rfl⟩
    obtain ⟨Z₀,hZ,_,⟨Y₀,_,rfl⟩,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨hz,hh⟩ := mem_sublevel.mp hZ
    have hf : vertical F F = 0 := by
      have hr : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
      rw [vertical_free F l.free,hr,map_zero]
    have heq : vertical F Z₀ = vertical F Q := by
      change Z₀+F*Y₀=Q at he
      rw [←he,map_add,map_mul,hf,zero_mul,add_zero]
    obtain ⟨e,he',hv⟩ := ho _ hQ hd _ hz heq
    exact ((hh e he').not_ge hv).elim
  have c : T ⊓ times F V ≤ times F (w.sublevel q (i+1) (n+1+x)) := by
    rintro _ ⟨h,R',_,rfl⟩
    exact ⟨_,mul_sublevel l sc hs h,rfl⟩
  have ha := Submodule.finrank_mono a
  have hb := Submodule.finrank_mono b
  have hc := Submodule.finrank_mono c
  have hd := Submodule.finrank_sup_add_finrank_inf_eq L (successive U F i)
  have he := Submodule.finrank_sup_add_finrank_inf_eq T (times F V)
  rw [rank_times l.prime.ne_zero] at hb hc he
  dsimp only [L,T,V,q] at *
  omega
end Tilt
end Iris71.Geo.Radial.Sea
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System} {w : Tilt} {x : ℚ}

abbrev Slice (q : Tray) (i : ℕ) := ↥({e | allowed q i 0 e} : Set Vector5)
instance sliceFintype (q : Tray) (i : ℕ) : Fintype (Slice q i) :=
  Fintype.ofEquiv _ (shelfEquiv q i 0).symm

theorem slice_card (q : Tray) (i : ℕ) :
    Fintype.card (Slice q i) = finrank Ω (bin q i 0) := by
  rw [bin,finrank_eq_card_basis (basisRestrictSupport Ω _)]

def hits (w : Tilt) (q : Tray) (i : ℕ) (s : ℚ) :=
  ∑ a : Slice q i, if s ≤ w.pay i a.val then (1:ℚ) else 0

theorem hits_eq (w : Tilt) (q : Tray) (i : ℕ) (s : ℚ) :
    w.hits q i s = (finrank Ω (bin q i 0):ℚ) - finrank Ω (w.sublevel q i s) := by
  let u := fun e : Vector5 => allowed q i 0 e
  let v := fun e : Vector5 => w.pay i e < s
  let e : {a : Slice q i // v a.val} ≃ {a // u a ∧ v a} := Equiv.subtypeSubtypeEquivSubtypeInter u v
  let inst : Fintype {a // u a ∧ v a} := Fintype.ofEquiv {a : Slice q i // v a.val} e
  have hc : finrank Ω (w.sublevel q i s) = Fintype.card {a : Slice q i // v a.val} := by
    rw [sublevel,finrank_eq_card_basis (basisRestrictSupport Ω _)]
    exact Fintype.card_congr e.symm
  rw [hits,←slice_card,hc,Fintype.card_subtype (fun a : Slice q i => v a.val)]
  rw [eq_sub_iff_add_eq]
  have he : ((univ.filter fun a : Slice q i => v a.val).card:ℚ) =
      ∑ a : Slice q i, if v a.val then (1:ℚ) else 0 := by rw [sum_boole]
  rw [he,←sum_add_distrib]
  have h : ∀ a : Slice q i, (if s ≤ w.pay i a.val then (1:ℚ) else 0) +
      (if v a.val then 1 else 0) = 1 := by
    intro a
    dsimp only [v]
    split <;> split <;> linarith
  simp_rw [h]
  simp

theorem integer_steps (t : ℕ) (s : ℚ) :
    (∑ n ∈ range t, if (n+1:ℚ) ≤ s then (1:ℚ) else 0) = (min t ⌊s⌋₊:ℕ) := by
  have h : (range t).filter (fun n : ℕ => (n+1:ℚ) ≤ s) = range (min t ⌊s⌋₊) := by
    ext n
    simp only [mem_filter,mem_range,lt_min_iff]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hn;exact Nat.le_floor (by push_cast;exact hn)
    intro hn
    have hs : 0 ≤ s := by
      by_contra! he
      rw [Nat.floor_of_nonpos he.le] at hn
      omega
    have hn' : n+1 ≤ ⌊s⌋₊ := hn
    exact le_trans (by exact_mod_cast hn' : (n+1:ℚ) ≤ ⌊s⌋₊) (Nat.floor_le hs)
  rw [sum_boole,h,card_range]

theorem rise (r x : ℚ) (t : ℕ) (hx : 0 ≤ x) :
    ((min t ⌊r⌋₊:ℕ):ℚ) - (min t ⌊r-x⌋₊:ℕ) ≤ x+1 := by
  by_cases hr : r ≤ 0
  · rw [Nat.floor_of_nonpos hr,_root_.min_zero,Nat.cast_zero]
    linarith [Nat.cast_nonneg (α:=ℚ) (min t ⌊r-x⌋₊)]
  have ha := Nat.floor_le (lt_of_not_ge hr).le
  have hb := Nat.lt_floor_add_one (r-x)
  simp only [Nat.cast_min]
  rw [sub_le_iff_le_add]
  by_cases h : (t:ℚ) ≤ ⌊r-x⌋₊
  · rw [min_eq_left h]
    linarith [min_le_left (t:ℚ) (⌊r⌋₊:ℚ)]
  rw [min_eq_right (le_of_not_ge h)]
  linarith [min_le_right (t:ℚ) (⌊r⌋₊:ℚ)]

theorem hits_diff (w : Tilt) (q : Tray) (i t : ℕ) (hx : 0 ≤ x) :
    (∑ n ∈ range t, (w.hits q i (n+1)-w.hits q i (n+1+x))) ≤
      (x+1)*finrank Ω (bin q i 0) := by
  have hh := sum_le_sum (s:=univ) (fun a (_:a ∈ (@univ (Slice q i) _)) => rise (w.pay i a.val) x t hx)
  rw [sum_const,card_univ,nsmul_eq_mul,slice_card,mul_comm] at hh
  have hm (a b : ℚ) : a+x ≤ b ↔ a ≤ b-x := by constructor <;> intro <;> linarith
  simp only [hits,←sum_sub_distrib,hm]
  rw [sum_comm]
  simp_rw [sum_sub_distrib,integer_steps]
  rwa [sum_sub_distrib] at hh

theorem hits_first (w : Tilt) (q : Tray) (t : ℕ) (hc : 0 ≤ w.c) (hs : 0 ≤ w.scale) :
    (∑ n ∈ range t, w.hits q 0 (n+1)) ≤ ∑ a : Slice q 0, w.pay 0 a.val := by
  unfold hits
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [integer_steps,Nat.cast_min]
  exact min_le_of_right_le (Nat.floor_le (by unfold pay;rw [Nat.cast_zero,mul_zero,add_zero];positivity))
theorem one_layer (l : PlaneLaw P F d) (sc : 0 ≤ w.scale)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x)
    (hu : U ≤ bin (tray F A B) 0 0)
    (ho : ∀ i < k, w.excludes F U (tray F A B) i n)
    (hk : mass (tray F A B) k 0 = 0) :
    (finrank Ω U:ℚ) ≤ w.hits (tray F A B) 0 (n+1) +
    ∑ i ∈ range k, (w.hits (tray F A B) (i+1) (n+1)-w.hits (tray F A B) (i+1) (n+1+x)) := by
  let q := tray F A B
  let f (i : ℕ) := (finrank Ω (successive U F i):ℚ) - w.hits q i (n+1)
  have hstep (i : ℕ) (hi : i ∈ range k) :
      f i - f (i+1) ≤ w.hits q (i+1) (n+1) - w.hits q (i+1) (n+1+x) := by
    have h := Nat.cast_le (α:=ℚ) |>.mpr (rank_step l sc hs hu (ho i (mem_range.mp hi)))
    simp only [Nat.cast_add] at h
    simp only [f,hits_eq,q]
    linarith only [h]
  have he := sum_le_sum hstep
  have hb := sum_backward f 0 k
  simp only [zero_add] at hb
  rw [hb] at he
  have hz := mass_six q k 0
  have hk' : mass q k 0 = 0 := hk
  rw [hk',zero_mul,zero_mul] at hz
  have hl : f k ≤ 0 := by
    have h₀ := Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (success_le l hu k))
    have h₁ : 0 ≤ w.hits q k (n+1) := by
      unfold hits
      apply sum_nonneg; intro a _;split <;> norm_num
    unfold f
    dsimp only [q] at *
    linarith only [hz,h₀,h₁]
  have h0 : f 0 = (finrank Ω U:ℚ) - w.hits q 0 (n+1) := by unfold f;rw [success_zero]
  rw [h0] at he
  dsimp only [q] at *
  linarith only [he,hl]

theorem tally (l : PlaneLaw P F d) (sc : 0 ≤ w.scale) (hc : 0 ≤ w.c)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x) (hx : 0 ≤ x) {V : ℕ → System}
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < k, w.excludes F (V n) (tray F A B) i n)
    (hk : mass (tray F A B) k 0 = 0) (t : ℕ) :
    (∑ n ∈ range t, (finrank Ω (V n):ℚ)) ≤
      (∑ a : Slice (tray F A B) 0, w.pay 0 a.val) +
      (x+1)*series k (fun j => (finrank Ω (bin (tray F A B) j 0):ℚ)) := by
  have hf := sum_le_sum (s:=range t) fun n _ => one_layer l sc hs (hu n) (ho n) hk
  rw [sum_add_distrib] at hf
  refine hf.trans (add_le_add (hits_first w _ t hc sc) ?_)
  rw [sum_comm,series,mul_sum]
  exact sum_le_sum fun i _ => hits_diff w _ (i+1) t hx
end Tilt
end Iris71.Geo.Radial.Sea
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System} {w : Tilt} {x : ℚ}

private def bar : Tilt := ⟨1,0,0,0,1⟩

theorem high_card (q : Tray) (j : ℕ) :
    (∑ a : Slice q 0, if j ≤ a.val 2 then (1:ℚ) else 0) = (finrank Ω (bin q 0 j):ℚ) := by
  have he : bar.sublevel q 0 j = fringe q 0 j := by
    apply Submodule.ext
    intro Q
    rw [mem_sublevel,fringe,Submodule.mem_inf,mem_restrictSupport_iff]
    simp only [pay,bar,key,zero_mul,one_mul,add_zero,zero_add,Nat.cast_lt]
    exact ⟨fun h => ⟨h.1,fun _ he => h.2 _ he⟩,fun h => ⟨h.1,fun _ he => h.2 he⟩⟩
  have hh := hits_eq bar q 0 j
  rw [he] at hh
  simp only [hits,pay,key,bar,zero_mul,one_mul,add_zero,zero_add,Nat.cast_le] at hh
  rw [hh]
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (fringe q 0 j)
    (times (MvPolynomial.X 2 ^ j) (bin q 0 j))
  have hx : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [split_jet,cut_disjoint,finrank_bot,add_zero,rank_times hx] at hr
  rw [hr,Nat.cast_add]
  ring

theorem vertical_sum (q : Tray) :
    6*(∑ a : Slice q 0, (a.val 2:ℚ)) = (column q.A q.B 0:ℚ)*q.a*q.b := by
  rw [←first_full,series,Finset.sum_mul,Finset.sum_mul]
  simp_rw [←mass_six,←high_card]
  rw [←Finset.mul_sum,sum_comm (s:=range 14447)]
  refine congrArg (fun z : ℚ => 6*z) ?_
  apply sum_congr rfl
  intro a _
  have hu : allowed q 0 0 a.val := a.property
  have hl : a.val 2 ≤ 14447 := by unfold allowed at hu; omega
  have he : (range 14447).filter (fun j : ℕ => j+1 ≤ a.val 2) = range (a.val 2) := by
    ext j; simp only [mem_filter,mem_range];omega
  rw [sum_boole,he,card_range]

theorem side_sum (q : Tray) :
    2*(∑ a : Slice q 0, (a.val 4:ℚ)) ≤ (q.b:ℚ)*q.B*finrank Ω (bin q 0 0) := by
  let f (z : ShelfBox q 0 0) := (z.2.2.val:ℚ)
  have he : (∑ a : Slice q 0, (a.val 4:ℚ)) = ∑ z, f z :=
    Fintype.sum_equiv (shelfEquiv q 0 0) _ f (fun _ => rfl)
  let flip : ShelfBox q 0 0 ≃ ShelfBox q 0 0 :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) Fin.revPerm)
  have hh : (∑ z, f z) = ∑ z, f (flip z) := (Fintype.sum_equiv flip _ f (fun _ => rfl)).symm
  have hl (z : ShelfBox q 0 0) : f z+f (flip z) ≤ (q.b:ℚ)*q.B := by
    change (z.2.2.val:ℚ) + (z.2.2.rev.val:ℚ) ≤ _
    exact_mod_cast (show z.2.2.val + z.2.2.rev.val ≤ q.b*q.B by
      have := z.2.2.isLt
      simp only [Fin.val_rev,Nat.sub_zero] at *
      omega)
  rw [he,two_mul,←slice_card,Fintype.card_congr (shelfEquiv q 0 0)]
  nth_rw 2 [hh]
  rw [←sum_add_distrib]
  refine (sum_le_sum (s:=univ) fun z _ => hl z).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

end Tilt
end Iris71.Geo.Radial.Sea
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System} {w : Tilt} {x : ℚ}
variable {p : Pitch} {m : ℚ} {r : ℕ}

theorem intercept (w : Tilt) (q : Tray) (sc : 0 ≤ w.scale)
    (hc : w.c+w.scale*w.s*((q.b:ℚ)*q.B)/2 ≤ m*p.c)
    (hv : w.scale*w.v ≤ m*p.v) :
    6*(∑ a : Slice q 0, w.pay 0 a.val) ≤
      m*(p.c*(wall q:ℚ)+p.v*(column q.A q.B 0:ℚ))*q.a*q.b := by
  have h : ∀ a : Slice q 0, w.pay 0 a.val =
      w.c+w.scale*w.v*(a.val 2)+w.scale*w.s*(a.val 4) := by
    intro a
    unfold pay key
    push_cast
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_const,
    card_univ,nsmul_eq_mul,slice_card]
  have hh := mul_le_mul_of_nonneg_left (side_sum q) (show 0 ≤ w.scale*w.s by positivity)
  have ha := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) (finrank Ω (bin q 0 0)))
  have hb := mul_le_mul_of_nonneg_right hv
    (show (0:ℚ) ≤ ∑ a : Slice q 0, (a.val 2:ℚ) by positivity)
  have h0 : 6*(finrank Ω (bin q 0 0):ℚ) = (wall q:ℚ)*q.a*q.b := by
    rw [mass_six,first_mass,wall]
    push_cast;ring
  linarith only [hh,ha,hb,congrArg (fun z : ℚ => m*p.c*z) h0,
    congrArg (fun z : ℚ => m*p.v*z) (vertical_sum q)]

theorem raw (p : Pitch) (q : Tray) (r k : ℕ) (g : Grid (mass q))
    (hg : p.good q r k = true) :
    4*(p.c*(wall q:ℚ)+p.v*(column q.A q.B 0:ℚ)+
      ((denRoof:ℚ)-p.u)*series (r*k) (fun i => mass q i 0)) ≤ (p.units q r k:ℚ) := by
  have h := p.flat_sum hg g
  simp only [Pitch.roof] at h
  unfold Pitch.units
  apply le_trans _ (nat_sub_up _ _)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,show 0 ≤ (4:ℚ)*p.t*column q.A q.B (p.stop 0) by positivity,
    show 0 ≤ (p.z:ℚ)*p.y*p.diag q r k by positivity]

theorem bound (l : PlaneLaw P F d) (ha : 0 < planeA F) (hb : 0 < planeB F)
    (sc : 0 ≤ w.scale) (hc : 0 ≤ w.c)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x) (hx : 0 ≤ x) {V : ℕ → System}
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < r*k, w.excludes F (V n) (tray F A B) i n)
    (hm : 0 ≤ m) (h₀ : w.c+w.scale*w.s*((planeB F:ℚ)*B)/2 ≤ m*p.c)
    (h₁ : w.scale*w.v ≤ m*p.v) (h₂ : x+1 ≤ m*((denRoof:ℚ)-p.u))
    (hg : p.good (tray F A B) r k = true) (t : ℕ) :
    4*(6*(∑ n ∈ range t, (finrank Ω (V n):ℚ))) ≤
      m*(p.units (tray F A B) r k:ℚ)*planeA F*planeB F := by
  let q := tray F A B
  have g := mass_grid (A:=A) (B:=B) l ha hb
  have hz : mass q (r*k) 0 = 0 := by
    obtain ⟨_,_,_,_,hh⟩ := of_decide_eq_true hg
    exact grid_zero_at _ (by simpa [q] using hh)
  have he := tally l sc hc hs hx hu ho hz t
  have hi := intercept w q sc h₀ h₁
  have hj := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ series (r*k) (fun i => (finrank Ω (bin q i 0):ℚ)) by unfold series;positivity)
  have hs' : 6*series (r*k) (fun i => (finrank Ω (bin q i 0):ℚ)) =
      series (r*k) (fun i => mass q i 0)*q.a*q.b := by
    simp only [series,Finset.mul_sum,Finset.sum_mul,mass_six]
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (raw p q r k g hg) hm) (Nat.cast_nonneg q.a)) (Nat.cast_nonneg q.b)
  have hs'' := congrArg (fun z : ℚ => m*((denRoof:ℚ)-p.u)*z) hs'
  dsimp only [q,tray] at *
  linarith only [he,hi,hj,hs'',ht]
end Tilt
end Iris71.Geo.Radial.Sea
end

section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}

def clipped (r : Tangent) (q : Tray) (i j τ B : ℕ) :=
  envelope r q i j τ-r.e*r.β*q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)
theorem LayerCaps.height_clip (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    (sizesAt q d w A B j τ 2:ℚ)+1 ≤ q.b*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)) := by
  have hw : (w:ℚ)+q.y*i = 28892 := by exact_mod_cast a.index
  have hb : (q.b:ℚ) ≠ 0 := by exact_mod_cast p.b.ne'
  have hy : 1 ≤ q.y := a.pos
  have h₁ : 1 ≤ (q.b:ℚ) := by exact_mod_cast p.b
  have h₂ : 1 ≤ (q.y:ℚ) := by exact_mod_cast hy
  have h₃ : 0 ≤ (q.b:ℚ)*(2*q.y-1) := mul_nonneg (by positivity) (by linarith)
  change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1 ≤ _
  have heq : (q.b:ℚ)*((B:ℚ)/q.b) = B := mul_div_cancel₀ _ hb
  dsimp only [boundV]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub a.jw,Nat.cast_sub hy]
  have he := mul_le_mul_of_nonneg_left a.k h₃
  linarith only [he,h₁,congrArg (fun z : ℚ => q.b*z) hw,
    congrArg (fun z : ℚ => q.y*z) heq]
theorem LayerCaps.combined_clip (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    ((sizesAt q d w A B j τ 1 + p7000*sizesAt q d w A B j τ 2:ℕ):ℚ) ≤ p7000*q.b*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)) := by
  have hp : 0 < (p7000:ℚ) := by norm_num [p7000]
  have ht : (sizesAt q d w A B j τ 1:ℚ) ≤ p7000 := by exact_mod_cast (a.first_bound p).le
  rw [Nat.cast_add,Nat.cast_mul]
  calc
    _ ≤ (p7000:ℚ) + p7000*sizesAt q d w A B j τ 2 := add_le_add ht le_rfl
    _ = (p7000:ℚ)*((sizesAt q d w A B j τ 2:ℚ)+1) := by ring
    _ ≤ _ := by
      rw [mul_assoc (p7000:ℚ) (q.b:ℚ)]
      exact mul_le_mul_of_nonneg_left (a.height_clip p) hp.le
theorem LayerCaps.vpos_clip (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    0 ≤ (boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)) := by
  have hp : 0 < (q.b:ℚ) := by exact_mod_cast p.b
  exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height_clip p)) hp
theorem LayerCaps.finish_clip (a : LayerCaps q i j d w A B τ) (p : Fits r q h)
    (hc : n+1 ≤ 3*h*(i+j)+(band.tip+h)*m)
    (hm : 0 < m → (m:ℚ) ≤ (r.L+r.α)*sizesAt q d w A B j τ 0 + r.β*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b))) :
    (n+1:ℚ) ≤ (3*h:ℚ)*clipped r q i j τ B := by
  have h₀ : (n+1:ℚ) ≤ (3*h:ℚ)*(i+j)+(band.tip+h:ℚ)*m := by exact_mod_cast hc
  have hp := a.vpos_clip p
  have hs : 0 ≤ r.L+r.α := add_nonneg p.Lpos.le p.α
  have h₁ : (m:ℚ) ≤ (r.L+r.α)*boundX q i j τ+r.β*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
    rcases Nat.eq_zero_or_pos m with h|h
    · rw [h,Nat.cast_zero]
      exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
    exact hm h
  have h₂ := mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ r.e*(3*h) by exact (le_trans (by positivity) p.ebound))

  dsimp only [clipped,envelope,boundX,boundK,boundV] at h₃ ⊢
  linarith only [h₀,h₂,h₃]
def TrimPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h n i A B d : ℕ}
    {P : Ideal R} {F Q : R} {G : Root F} {H : Raw} {r : Tangent},
    Site g s t h → 910 ≤ h → h ≤ 5460 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    Fits r (tray F A B) h →
    (∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z)) →
    r.μ*p7000*planeB F < (Γ.card:ℚ) →
    Q ∈ successive (liftSpace g s t h (planeA F*A) (planeB F*B) n) F i →
    ¬F ∣ Q → ∀ Q₀ ∈ bin (tray F A B) i 0, vertical F Q₀ = vertical F Q →
    ∃ e ∈ Q₀.support, (vertical F Q).rootMultiplicity G ≤ e 2 ∧
      (n+1:ℚ) ≤ (3*h:ℚ)*clipped r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree) (e 4)
theorem trim_price (v : WideValue) : TrimPrice := by
  intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn Q₀ h₀ heq
  let j := (vertical F Q).rootMultiplicity G
  obtain ⟨d',w,A',B',c₀,hD⟩ := Law.sizes l hn (show (vertical F Q).rootMultiplicity G = j from rfl)
    (success_le p u.layers_le i hq)
  have hne : ¬F ∣ Q₀ := by
    rintro ⟨a,rfl⟩
    apply hn
    apply vertical_dvd l.prime l.free l.balance.positive
    have hv : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [←heq,map_mul,vertical_free F l.free,hv,map_zero,zero_mul]
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup _ (support_nonempty.mpr
    (show Q₀ ≠ 0 by rintro rfl;exact hne (dvd_zero _))) (fun e : Vector5 => e 2)
  have ha' : j ≤ a 2 := by
    have hx := l.root_le (G:=G) hne
    rw [heq,degreeOf_eq_sup,ea] at hx
    exact hx
  let top := Q₀.support.filter (fun e => j ≤ e 2)
  obtain ⟨e,he,ee⟩ := exists_mem_eq_sup _ (show top.Nonempty from
    ⟨a,mem_filter.mpr ⟨ha,ha'⟩⟩) (fun u : Vector5 => u 4)
  obtain ⟨he₀,hj⟩ := mem_filter.mp he
  refine ⟨e,he₀,hj,?_⟩
  have hB := (mem_bin.mp h₀ e he₀).2.2.2
  let big := planeA F*A-planeA F*i-1
  have hleft : A' ≤ big := by
    have hl' := c₀.left
    dsimp only [tray] at hl'
    unfold big
    omega
  have hD' : Dims Q d' w big B' := by
    intro a ha
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hD a ha
    exact ⟨h₁,h₂,h₃.trans hleft,h₄⟩
  have c : LayerCaps (tray F A B) i j d' w big (e 4) (vertical F Q).natDegree :=
    { c₀ with
      right := hB
      left := by
        have hl' := c₀.left
        dsimp only [tray,big] at *
        omega }
  have hh' : Higher Q₀ d' w big (e 4) j := by
    intro u hu hv
    have ⟨hd,hw,ha,_⟩ := mem_bin.mp h₀ u hu
    have hd' := c.total
    have hw' := c.index
    have left := c₀.left
    refine ⟨by omega,by omega,?_,(le_sup (s:=top) (f:=fun u : Vector5 => u 4)
      (mem_filter.mpr ⟨hu,hv⟩)).trans_eq ee⟩
    dsimp only [tray,big] at left ha ⊢
    omega
  obtain ⟨m,hm,hstep⟩ := cover_steps h n i j
  apply c.finish_clip u hm
  intro hpos
  have hw : w/2 < p7000 := by have := c.index;unfold p7000;omega
  obtain ⟨f,hf,hb,hV⟩ := Law.high_sweep l hD' hh' heq hn hw (show (vertical F Q).rootMultiplicity G = j from rfl)
    (show 3*h ≤ band.tip+h by have := band.long; omega) (hstep hpos)
  have h₀ : ∀ k, degreeOf k f ≤ sizesAt (tray F A B) d' w big (e 4) j (vertical F Q).natDegree k := hb
  obtain ⟨hc,he,hd⟩ := collapse_bounds hf ((h₀ 1).trans_lt (c.first_bound u))
  refine u.measure v pk hl hh hs hpos hc
    (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
    (hd.trans (h₀ 0)) ?_ u.b ht (c.combined_clip u)
  intro z he'
  apply collapse_order (seeds_eq g s z)
  apply hV _ (hz z he')
  change F^i*Q ∈ liftSpace g s t h (planeA F*A) (planeB F*B) n at hq
  exact hq.2 _ ⟨z,hs he',rfl⟩
end Iris71.Geo.Radial.Sea
end
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
open Iris71.Certificate

structure Beam where
  c : ℕ
  u : ℕ
  v : ℕ
  z : ℕ
  s : ℕ
  g : ℕ
def Cue.beam (u : Cue) (r : Ticket) (lo hi : ℕ) : Beam :=
  let v := denRoof-u.vert r lo hi
  let z := 2*u.bend r lo hi
  let s := 2*capE lo*u.β*r.y
  ⟨u.origin r lo hi,u.horiz r lo hi,v,z,s+(s*z+(v-z)-1)/(v-z),s⟩
namespace Beam
def pad : ℕ := 740740740740740740741
def mulAt (h : ℕ) := (3*h:ℚ)/denRoof
def slope (p : Beam) (h : ℕ) := mulAt h*((denRoof:ℚ)-↑(p.u+(p.s-p.g):ℕ))
def tilt (p : Beam) (h b B : ℕ) : Tilt :=
  ⟨p.v*b,p.s,mulAt h*((p.c:ℚ)-p.g*B),mulAt h*((denRoof:ℚ)-p.u+p.g),mulAt h/b⟩
def pitch (p : Beam) (B : ℕ) : Pitch :=
  ⟨p.c-(2*p.g-p.s)*B/2,p.u+(p.s-p.g)-pad,p.v,1,0,1⟩
def check (p : Beam) (B : ℕ) := decide (pad ≤ p.u+(p.s-p.g) ∧ p.u+(p.s-p.g) ≤ denRoof ∧
  0 < p.v ∧ p.z ≤ p.v ∧ p.g*p.v ≤ (p.v-p.z)*p.s ∧ p.g ≤ p.s ∧
  p.s ≤ 2*p.g ∧ p.g*B ≤ p.c)
variable {p : Beam} {B b h i j τ : ℕ} {e : Vector5} {u : Cue} {r : Ticket}
theorem mul_pos (h : ℕ) : 0 ≤ mulAt h :=
  div_nonneg (by positivity) denRoof_pos.le
theorem tilt_eq (p : Beam) (h B i : ℕ) (hb : 0 < b) (e : Vector5) :
    (p.tilt h b B).pay i e = mulAt h*((p.c:ℚ)+((denRoof:ℚ)-p.u)*i+
      (p.v*e 2+p.s*((e 4:ℚ)/b))-p.g*((B:ℚ)-i)) := by
  have hb' : (b:ℚ) ≠ 0 := by positivity
  simp only [tilt,Tilt.pay,Tilt.key,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

theorem splice (v z s g j τ m B a : ℚ)
    (hv : 0 < v) (hz : 0 ≤ z) (h₀ : z ≤ v)
    (hg : g*v ≤ (v-z)*s) (hb : 0 ≤ a)
    (ht : v*τ ≤ m) (hj : v*j+s*a ≤ m) :
    v*j+z*(τ-j)-g*(B-a) ≤ m-g*B := by
  apply le_of_mul_le_mul_left _ hv
  linarith only [mul_le_mul_of_nonneg_left ht hz,
    mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr h₀),
    mul_le_mul_of_nonneg_right hg hb]
theorem cut (ok : p.check B = true) (hb : 0 < b) (_he : e 4+b*i < b*B)
    (hj : j ≤ e 2) {f : Vector5}
    (ht : p.v*b*τ ≤ p.v*b*f 2+p.s*f 4)
    (hm : p.v*b*e 2+p.s*e 4 ≤ p.v*b*f 2+p.s*f 4) :
    mulAt h*((p.c:ℚ)+((denRoof:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-
      p.g*((B:ℚ)-i-(e 4:ℚ)/b)) ≤ (p.tilt h b B).pay i f := by
  obtain ⟨_,_,hv,hz,hg,_,_,_⟩ := of_decide_eq_true ok
  have h₀ : (p.g:ℚ)*p.v ≤ ((p.v:ℚ)-p.z)*p.s := by
    rw [← Nat.cast_sub hz]
    exact_mod_cast hg
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  let m : ℚ := p.v*f 2+p.s*((f 4:ℚ)/b)
  have ht' : (p.v:ℚ)*τ ≤ m := by
    have h₁ := Nat.cast_le (α:=ℚ) |>.mpr ht
    push_cast at h₁
    unfold m
    field_simp
    linarith only [h₁]
  have hj' : (p.v:ℚ)*j+p.s*((e 4:ℚ)/b) ≤ m := by
    have h₁ := Nat.cast_le (α:=ℚ) |>.mpr ((Nat.add_le_add_right (Nat.mul_le_mul_left (p.v*b) hj) (p.s*e 4)).trans hm)
    push_cast at h₁
    unfold m
    field_simp
    linarith only [h₁]
  have hcut := splice _ _ _ _ _ _ _ ((B:ℚ)-i) _ (by exact_mod_cast hv) (by positivity)
    (by exact_mod_cast hz) h₀ (by positivity) ht' hj'
  rw [tilt_eq p _ _ _ hb]
  apply mul_le_mul_of_nonneg_left _ (mul_pos h)
  dsimp only [m] at hcut
  linarith only [hcut]
end Beam
open Beam Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : Ticket} {u : Cue} {lo hi h i j τ a b : ℕ}
theorem Cue.short (hy : 0 < r.y) (hx : r.y ≤ r.x)
    (ok : (u.beam r lo hi).check u.B = true) (a b i j τ B : ℕ) :
    let p := u.beam r lo hi
    (denRoof:ℚ)*clipped (u.tangent lo hi) (u.box r a b) i j τ B =
      (p.c:ℚ)+((denRoof:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-p.g*((u.B:ℚ)-i-(B:ℚ)/b) := by
  obtain ⟨_,_,hv,_⟩ := of_decide_eq_true ok
  change 0 < denRoof-u.vert r lo hi at hv
  have he : u.vert r lo hi ≤ denRoof := by omega
  dsimp only [clipped]
  rw [mul_sub,u.line lo hi a b i j τ hy hx]
  simp only [beam,Nat.cast_sub he,Nat.cast_mul,Nat.cast_ofNat]
  simp only [tangent,box,rat,denRoof,scale12]
  norm_num
  ring

theorem Cue.beam_excludes {P : Ideal R} {F : R} {G : Root F} {H : Raw}
    {g : Decoders} {s : K} {t Γ : Finset K} {d n : ℕ}
    (tp : TrimPrice) (pk : Site g s t h) (hl : 910 ≤ h) (hh : h ≤ 5460)
    (ht : Γ ⊆ t) (l : PlaneLaw P F d) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (fit : Fits (u.tangent lo hi) (tray F u.A u.B) h)
    (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (hbig : (u.tangent lo hi).μ*p7000*planeB F < (Γ.card:ℚ))
    (eq : tray F u.A u.B = u.box r (planeA F) (planeB F))
    (hy : 0 < r.y) (hx : r.y ≤ r.x) (ok : (u.beam r lo hi).check u.B = true) (i : ℕ) :
    ((u.beam r lo hi).tilt h (planeB F) u.B).excludes F
      (liftSpace g s t h (planeA F*u.A) (planeB F*u.B) n) (tray F u.A u.B) i n := by
  intro Q hQ hd Q₀ h₀ he
  have hne : ¬F ∣ Q₀ := by
    rintro ⟨a,rfl⟩
    apply hd
    apply vertical_dvd p.prime p.free p.balance.positive
    have hv : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [←he,map_mul,vertical_free F p.free,hv,map_zero,zero_mul]
  obtain ⟨e,he',hj,ht'⟩ := tp pk hl hh ht l gr p fit hs hbig hQ hd Q₀ h₀ he
  let q := u.beam r lo hi
  let key := fun e : Vector5 => q.v*planeB F*e 2+q.s*e 4
  have hQ₀ := support_nonempty.mpr (show Q₀ ≠ 0 by rintro rfl;exact hne (dvd_zero _))
  obtain ⟨f,hf,ef⟩ := exists_mem_eq_sup _ hQ₀ key
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup _ hQ₀ (fun e : Vector5 => e 2)
  have hd' : (vertical F Q).natDegree ≤ a 2 := by
    rw [←he,←ea,←degreeOf_eq_sup]
    exact Polynomial.natDegree_map_le.trans (unpack_degree 2 Q₀)
  have hm : q.v*planeB F*(vertical F Q).natDegree ≤ key f :=
    (Nat.mul_le_mul_left _ hd').trans ((Nat.le_add_right _ _).trans ((le_sup (f:=key) ha).trans_eq ef))
  refine ⟨f,hf,ht'.trans (le_trans (le_of_eq ?_) (Beam.cut (h:=h) ok fit.b
    ((mem_bin.mp h₀ e he').2.2.2) hj hm ((le_sup (f:=key) he').trans_eq ef)))⟩
  rw [eq,← Cue.short hy hx ok (planeA F)]
  unfold mulAt
  field_simp [denRoof_pos.ne']
  rfl
end Iris71.Geo.Radial.Sea
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Beam
variable {p : Beam} {h b B : ℕ} {F : R}

theorem prop (ok : p.check B = true) (hb : 0 < b) (hh : 901 ≤ h) :
    let w := p.tilt h b B
    let d := p.pitch B
    0 ≤ w.scale ∧ 0 ≤ w.c ∧ w.h ≤ w.scale*(w.s*b:ℕ)+p.slope h ∧ 0 ≤ p.slope h ∧
    w.c+w.scale*w.s*((b:ℚ)*B)/2 ≤ mulAt h*d.c ∧ w.scale*w.v ≤ mulAt h*d.v ∧
    p.slope h+1 ≤ mulAt h*((denRoof:ℚ)-d.u) := by
  obtain ⟨hl,hu,_,_,_,hs,hd,hc⟩ := of_decide_eq_true ok
  have hb' : (b:ℚ) ≠ 0 := by positivity
  have hm := mul_pos h
  have h₀ : (p.g:ℚ)*B ≤ p.c := by exact_mod_cast hc
  have h₂ : (↑(p.u+(p.s-p.g):ℕ):ℚ) ≤ denRoof := by exact_mod_cast hu
  dsimp only [tilt,pitch,slope]
  refine ⟨by positivity,mul_nonneg hm (sub_nonneg.mpr h₀),?_,
    mul_nonneg hm (sub_nonneg.mpr h₂),?_,?_,?_⟩
  · rw [Nat.cast_mul,show mulAt h/(b:ℚ)*((p.s:ℚ)*b) = mulAt h*p.s by field_simp]
    rw [Nat.cast_add,Nat.cast_sub hs]
    exact le_of_eq (by ring)
  · have hl' : ((2*p.g-p.s)*B/2:ℕ)*2 ≤ (2*p.g-p.s)*B := Nat.div_mul_le_self _ _
    have hl'' := Nat.cast_le (α:=ℚ) |>.mpr hl'
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_ofNat] at hl''
    have hl₀ := nat_sub_up p.c ((2*p.g-p.s)*B/2)
    have he : (p.c:ℚ)-p.g*B+p.s*B/2 ≤ (↑(p.c-(2*p.g-p.s)*B/2:ℕ):ℚ) := by
      linarith only [hl'',hl₀]
    rw [show mulAt h/b*p.s*((b:ℚ)*B)/2 = mulAt h*(p.s*B/2) by field_simp,
      ←mul_add]
    exact mul_le_mul_of_nonneg_left he hm
  · rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)
  · rw [Nat.cast_sub hl]
    have hmin : 1 ≤ mulAt h*pad := by
      have hh' : (901:ℚ) ≤ h := by exact_mod_cast hh
      norm_num [mulAt,pad,denRoof,scale12]
      linarith
    linarith only [hmin]

theorem under {a b lo h : ℕ} {V : ℕ → System} {P : Ideal R}
    {r k A : ℕ} (l : PlaneLaw P F 1)
    (hl : 0 < lo) (ht : lo ≤ h) (hh : 901 ≤ h)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ planeA F*A) (hb' : b ≤ planeB F*B)
    (pa : 0 < planeA F) (pb : 0 < planeB F)
    (ok : p.check B = true) (hg : (p.pitch B).good (tray F A B) r k = true)
    (hc : costCheck lo a b ((p.pitch B).units (tray F A B) r k) (wall (tray F A B)) = true)
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < r*k, (p.tilt h (planeB F) B).excludes F (V n) (tray F A B) i n)
    (t : ℕ) :
    6*(∑ n ∈ range t, (finrank Ω (V n):ℚ)) <
      density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)*planeA F*planeB F := by
  obtain ⟨sc,hcp,hs,hx,h₀,h₁,h₂⟩ := prop ok pb hh
  have ht' := Tilt.bound l pa pb sc hcp hs hx hu ho (mul_pos h) h₀ h₁ h₂ hg t
  have hd := density_compare hl ha hb hc
  have hw := mul_le_mul_of_nonneg_left (density_mono hl ha hb ht ha' hb')
    (show 0 ≤ (4:ℚ)*denRoof*88021*wall (tray F A B) by positivity)
  have hp : 0 < (h:ℚ) := by exact_mod_cast hl.trans_le ht
  have he : mulAt h*((p.pitch B).units (tray F A B) r k:ℚ) <
      4*(density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)) := by
    rw [mulAt,div_mul_eq_mul_div]
    apply (div_lt_iff₀ denRoof_pos).mpr
    linarith only [mul_lt_mul_of_pos_left hd hp,mul_le_mul_of_nonneg_left hw hp.le]
  have hu' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he
    (show (0:ℚ) < planeA F by exact_mod_cast pa)) (show (0:ℚ) < planeB F by exact_mod_cast pb)
  linarith only [hu',ht']
end Beam
end Iris71.Geo.Radial.Sea
end

/- IrisAxisRegular -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}

def Cue.tiltTest (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  let q := u.box r r.al r.bl
  let t := u.beam r lo hi
  let d := t.pitch u.B
  u.pre r lo hi && t.check u.B && d.good q u.step u.num &&
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
theorem Cue.tilt_regular (tp : TrimPrice) (sp : SupplyPrice7101) (pk : Site g s t h)
    (ht : Γ ⊆ t) (hl : lo ≤ h) (hh : h ≤ hi)
    (l : PlaneLaw P F 1) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = r.x) (hy : planeY F = r.y)
    (hc : Covered r (planeA F) (planeB F)) (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (ok : u.tiltTest r lo hi = true) (he : Coherent u r lo hi) :
    (Γ.card:ℚ) ≤ (u.tangent lo hi).μ*p7000*planeB F := by
  by_contra! hbig
  obtain ⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩ := he
  obtain ⟨fit,ha',_⟩ := coh _ _ _ hc hl hh
  simp only [tiltTest,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_,hok⟩,hgood⟩,hcost⟩ := ok
  let q := tray F u.A u.B
  let d := (u.beam r lo hi).pitch u.B
  have ha := h₂.trans_le hc.1
  have hb := h₃.trans_le hc.2.2.1
  have eq : q = u.box r (planeA F) (planeB F) := by simp only [q,box,tray,hx,hy]
  have hg : d.good q u.step u.num = true := eq.symm ▸
    (show d.good (u.box r (planeA F) (planeB F)) u.step u.num = true from hgood)
  have hv : costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q) = true := by
    rw [eq];exact hcost
  have hl' := h₀.trans hl
  have hh' := hh.trans h₁

  have fit' : Fits (u.tangent lo hi) (tray F u.A u.B) h := by change Fits _ q _;rw [eq];exact fit
  have hw := layer_lower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
  have he := Beam.under (V:=liftSpace g s t h (planeA F*u.A) (planeB F*u.B)) l
    (by omega : 0 < lo) hl (by omega) (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB)
    (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
    ha hb hok hg hv (fun _ => fit'.layers_le)
    (fun _ i _ => beam_excludes tp pk hl' hh' ht l gr p fit' hs hbig eq hy₀ hxy hok i)
    (Atlas71.Physical.Mixed.altitude 64485 88021 28892 (h+band.shift))
  exact he.not_ge hw
theorem Cue.tilt_valid (tp : TrimPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : u.tiltTest r lo hi = true) : r.validSea lo hi := by
  intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
  have hpre := ok
  simp only [Cue.tiltTest,Bool.and_eq_true] at hpre
  have he := coherent hpre.1.1.1
  have hc : Covered r (planeA F) (planeB F) := ⟨ha,ha',hb,hb'⟩
  obtain ⟨G,p⟩ := make_law l gr (he.2.2.1.trans_eq hy.symm)
  let test (z : K) : Prop := Regular F (jetH H) (botH H) (point g s z)
  let reg := Γ.filter test
  let bad := Γ.filter fun z => ¬test z
  have hr : reg ⊆ Γ := Finset.filter_subset ..
  have hb₁ : bad ⊆ Γ := Finset.filter_subset ..
  have hh₀ := tilt_regular tp sp pk (hr.trans ht) hl hh l gr p hx hy hc
    (fun z h => (mem_filter.mp h).2) ok he
  obtain ⟨lo₀,hi₀,_,_,_,_,_,_,he'⟩ := he
  obtain ⟨fit,_,hsa,hd,hpay⟩ := he' _ _ _ hc hl hh
  rw [← hy] at hsa
  rw [← hx,← hy] at hd hpay
  have hh₁ := bp pk (lo₀.trans hl) (hh.trans hi₀) (hb₁.trans ht) l gr p light
    (fun z h => hz z (hb₁ h)) (fun z h => (mem_filter.mp h).2) hsa (capL_bound hh) hd
  have hm : (reg.card:ℚ)+bad.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not test
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < Census.scale by norm_num [Census.scale])
  exact hn.trans (hm.symm.trans_le ((add_le_add hh₀ hh₁).trans hpay))

end Iris71.Geo.Radial.Sea
end
end


section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical.Mixed.Numeric
open Koala7054.Columns Koala7000.TriNodeRank Koala7000.Plucker
private theorem extendCols (f : ℕ → ℤ) (m n : ℕ) (p : ℕ → ℤ)
    (a b : ℤ) (ha : tally f m = a)
    (hd : ∀ k : ℕ, k < n → 60 * f (m+k) = p (k+1) - p k)
    (hb : 60*b = 60*a + (p n - p 0)) : tally f (m+n) = b := by
  suffices he : 60 * tally f (m+n) = 60 * tally f m + (p n - p 0) by
    rw [ha, ← hb] at he
    omega
  clear hb
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun k hk => hd k (Nat.lt_succ_of_lt hk))
    rw [Nat.add_succ, tally, mul_add, h₀, hd n (Nat.lt_succ_self _)]
    ring

/-- Pair consecutive columns in the middle range where the two clipped
lengths agree. This removes a division by two from the summand. -/
private theorem extendPairs (f : ℕ → ℤ) (m n : ℕ) (p : ℕ → ℤ)
    (a b : ℤ) (ha : tally f m = a)
    (hd : ∀ k : ℕ, k < n →
      60 * (f (m+2*k) + f (m+2*k+1)) = p (k+1) - p k)
    (hb : 60*b = 60*a + (p n - p 0)) : tally f (m+2*n) = b := by
  suffices he : 60 * tally f (m+2*n) = 60 * tally f m + (p n - p 0) by
    rw [ha, ← hb] at he
    omega
  clear hb
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun k hk => hd k (Nat.lt_succ_of_lt hk))
    rw [show m+2*n.succ = m+2*n+1+1 by omega, tally, tally, add_assoc,
      mul_add, h₀, hd n (Nat.lt_succ_self _)]
    ring

private theorem score88021_64485_0 : tally (columnRank 64485 88021 28892) 1785 = 70031349180478140 := by
  refine extendCols (columnRank 64485 88021 28892) 0 1785
    (fun i => let x := (i:ℤ); 240*x^4-54260040*x^3+1414061922360*x^2+1414116182640*x)
    0 70031349180478140 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (0+k)+1)
      (((((64485:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64485_1 : tally (columnRank 64485 88021 28892) 5355 = 541469762473516380 := by
  refine extendPairs (columnRank 64485 88021 28892) 1785 1785
    (fun i => let x := (i:ℤ); 10320*x^4-420375840*x^3+4512350288280*x^2+9072842012642040*x)
    70031349180478140 541469762473516380 score88021_64485_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (1785+2*k)+1)
      (((((64485:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1785+2*k):ℕ)+radius 28892 (1785+2*k)-1)+1).toNat/2) = 1785-k := by
    unfold radius; omega
  have hr0 : radius 28892 (1785+2*k) = (1785+2*k) := by unfold radius; omega
  have hc1 : min (radius 28892 (1785+2*k+1)+1)
      (((((64485:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1785+2*k+1):ℕ)+radius 28892 (1785+2*k+1)-1)+1).toNat/2) = 1785-k := by
    unfold radius; omega
  have hr1 : radius 28892 (1785+2*k+1) = (1785+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1785 by omega)]
  ring

private theorem score88021_64485_2 : tally (columnRank 64485 88021 28892) 14447 = 2538467288632296000 := by
  refine extendCols (columnRank 64485 88021 28892) 5355 9092
    (fun i => let x := (i:ℤ); 630*x^4-43336260*x^3+614632178970*x^2+10699236430635060*x)
    541469762473516380 2538467288632296000 score88021_64485_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (5355+k)+1)
      (((((64485:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5355+k):ℕ)+radius 28892 (5355+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (5355+k) = (5355+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64485_3 : tally (columnRank 64485 88021 28892) 28893 = 3396922077076781472 := by
  refine extendCols (columnRank 64485 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); -810*x^4+51629580*x^3-1231388143830*x^2+13021620307660980*x)
    2538467288632296000 3396922077076781472 score88021_64485_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (14447+k)+1)
      (((((64485:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (14447+k) ≤ 28892 by omega)]
  ring

theorem score88021_64485 : nodeFee 88021 28892 64485 = 3396922077076781472 := score88021_64485_3

def x88021_64485 : Stock := ⟨88021,28892,64485,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283076839756398456,73943983647320536⟩
theorem valid88021_64485 : x88021_64485.Verified := by
  apply Stock.verify x88021_64485 369979375806035561475168 4427
  · exact (stats88021).trans (by decide)
  · exact (score88021_64485).trans (by decide)
  · decide
end Atlas71.Physical.Mixed.Numeric
end

section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical Atlas71.Lift Atlas71.Crop Koala7000.Plucker Koala7054.Columns Koala7000.TriNodeRank
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (nodeL)
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Module Finset
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h τ C : ℕ} {w : K}

def credit (A B h : ℕ) : ℤ :=
  36*((A:ℤ)*B*(779906530890254092*h-229693525410967210108) -
    ((A:ℤ)+B)*h*15246162770275635472368)

theorem full_credit (A B h : ℕ) (ha : 0 < A) (hb : 0 < B) (hh : 2*h ≤ 131071+h) :
    credit A B h ≤ 36*balance h 64485 178353 (131071+h) 88021 28892 28892 (28892/2) 0 0 (A-1) (B-1) +
      (((A-1:ℕ):ℤ)+1)*(((B-1:ℕ):ℤ)+1)*rebate 64485 88021 28892 4836 (131071+h-2*h) (64485*178353) 0 := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  have hx := valid88021_64485
  obtain ⟨ct,cd,ci,cg,cr,_⟩ := hx
  unfold x88021_64485 at ct cd ci cg cr
  dsimp only at ct cd ci cg cr
  unfold credit balance rebate locBase ambBase
  rw [units,ct,cd,ci,cr,hc]
  push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
  have hl := mul_le_mul_of_nonneg_left cg (show 0 ≤ 36*((A:ℤ)+B)*h by positivity)
  change 36 * ((A:ℤ)+B)*h*↑(pluckerG 88021 28892 28892 14446 116913 0) ≤ 36 * ((A:ℤ)+B)*h*15246162770275635472368 at hl
  linarith only [hl,show 0 ≤ (A:ℤ)*B by positivity]

theorem obtain_full (A₀ B₀ : ℕ) (ha : 0 < A₀) (hb : 0 < B₀) (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree) (hlift : HasMixedLift g w t h τ C)
    (hlo : 970 ≤ h) (hhi : h ≤ 5460) :
    ∃ U, Donor 88021 28892 (altitude 64485 88021 28892 h) (A₀-1) (B₀-1) g w t h τ C C
      (credit A₀ B₀ h) U := by
  obtain ⟨low,hcap,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩ := hlift
  obtain ⟨m₀⟩ := (hsplit 0).motion
  obtain ⟨m₁⟩ := (hsplit 1).motion
  let word : I → L := fun i => algebraMap K L (r i)
  have hi : altitude 64485 88021 28892 h ≤ 6*K1.p := by
    unfold altitude
    change _ ≤ 6*2130706433
    omega
  refine ⟨impose Crt word 64485 88021 28892 0 0,low,le_rfl,hcap,hi,?_,?_⟩
  · have hp : h < K1.p := by change h < 2130706433; omega
    have hr := Diag.physical_rank_up (by omega : 0 < h) hp Dpole Crt word 64485 178353
      (131071+h) 88021 28892 0 0 (A₀-1) (B₀-1) 4836 (by decide) (by decide) (by decide)
      (by omega) (by omega)
    exact (full_credit A₀ B₀ h ha hb (by omega)).trans hr
  intro i ih P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+h := by
    rw [liftPoly,Polynomial.natDegree_map]
    have hh := c.degree z hz
    omega
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,hj']
  obtain ⟨ha',⟨hp,h₀⟩,h₁⟩ := hP
  exact order_motion m₀ m₁ ha' (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
    hit (hres z hz) hnode h₀ h₁ hsize low hcap (ih.trans_le hi)
    (Nat.sub_add_cancel ih.le).le (by rw [mul_add,←add_assoc];exact hm)
end Atlas71.Physical.Mixed.Numeric

namespace Iris71.Geo.Radial.Sea
open Atlas71.Physical.Mixed.Numeric
variable [band : Mode]

theorem cover_price {h A B : ℕ} (hh : band.start ≤ h) (ha : 0 < A) (hb : 0 < B) :
    36*(density h A B * (h*88021) * (A*B*15356474362984)) ≤ (credit A B (h+band.shift):ℚ) := by
  have h0 := band.low
  have hd := band.small
  have hp : 229693525410967210108 ≤ 779906530890254092*opening := by unfold opening;omega
  have hi : (band.start:ℚ) ≤ h := by exact_mod_cast hh
  have ha' : (0:ℚ) < A := by exact_mod_cast ha
  have hb' : (0:ℚ) < B := by exact_mod_cast hb
  have hl' : (0:ℚ) < band.start := by exact_mod_cast (show 0 < band.start by omega)
  have hc : 0 ≤ 229693525410967210108 - 779906530890254092*(band.shift:ℚ) := by
    have : (band.shift:ℚ) ≤ 50 := by exact_mod_cast hd
    linarith
  unfold density baseCost principal credit
  push_cast [Nat.cast_sub hp]
  unfold opening
  push_cast
  field_simp
  have v := mul_nonneg (sub_nonneg.mpr hi) (add_nonneg
    (mul_nonneg (mul_pos ha' hb').le hc)
    (show 0 ≤ ((A:ℚ)+B)*band.shift*15246162770275635472368 by positivity))
  linarith only [v]

theorem donor_price : SupplyPrice7101 := by
  intro g w t h A B pk _ _ ha _ hb _
  obtain ⟨⟨r,B₀,V,F,a,c,agree,he⟩,lo,hi,hs,_,hlift⟩ := pk
  obtain ⟨U,hu⟩ := obtain_full A B ha hb c agree he hlift lo hi
  exact le_of_mul_le_mul_left ((cover_price hs ha hb).trans hu.sum_rank) (by norm_num : (0:ℚ) < 36)
end Iris71.Geo.Radial.Sea
end
end
noncomputable section
namespace Iris71.Geo.Radial.Sea
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable [band : Mode]
theorem wide_price : WideValue := by
  intro g w t Γ h d e m f pk _ _ hs hp hl hf ha hd hv
  obtain ⟨⟨r,B,V,F,a,ch,agree,eq⟩,lo,hi,_⟩ := pk
  refine repeat_bound (pair_injective g w).injOn (samples72 ch agree eq lo hi hs)
    (weight_nn72 _) hp hl ?_ hf ha hd hv
  unfold weight72 rayRadius
  push_cast
  have hm : (0:ℚ) < m := by exact_mod_cast hp
  have hp₀ : (0:ℚ) < p7000 := by norm_num [p7000]
  field_simp
  linarith
end Iris71.Geo.Radial.Sea
end

namespace Iris71.Geo.Radial.Sea
open Iris71.Certificate
variable [band : Mode]

def fiveCheck (peak : Bool) (r : Ticket) : Bool :=
  decide (r.x=5 ∧ r.y=1 ∧ 0 < r.al ∧ r.ah ≤ 11000 ∧ 0 < r.bl ∧ r.bh ≤ 100 ∧
    Quintic.Catalog.charge peak r.ah r.bh * 10000000 ≤ r.rate)

def verify (peak : Bool) (r : Ticket) (u : Cue) (tilt : Bool) (hi : ℕ) : Bool :=
  easyCheck band.start r || fiveCheck peak r ||
  (if tilt then u.tiltTest r band.start hi else u.test r band.start hi)

end Iris71.Geo.Radial.Sea


noncomputable section
namespace Iris71.Geo.Radial.Sea
open Iris71.Certificate
set_option autoImplicit false
set_option maxHeartbeats 90000000
set_option maxRecDepth 65000
structure FlatRecord where
  x : ℕ
  y : ℕ
  A : ℕ
  B : ℕ
  step : ℕ
  count : ℕ
  up : Bool
  total : ℕ

def flatScalar (x y A B p k : ℕ) (up : Bool) :=
  sumN k fun i => flatUnits ⟨x,y,0,0,A,B⟩ p (p*i) up

def FlatRecord.ok (w : FlatRecord) : Bool :=
  decide (w.total = flatScalar w.x w.y w.A w.B w.step w.count w.up)

def FlatRecord.matchesPitch (w : FlatRecord) (d : Pitch) (q : Tray) (p k : ℕ) : Bool :=
  decide (w.x = q.x ∧ w.y = q.y ∧ w.A = q.A ∧ w.B = q.B ∧
    w.step = p ∧ w.count = k ∧ w.up = decide (d.u ≤ denRoof) ∧ d.z = 0)

def FlatRecord.units (w : FlatRecord) (d : Pitch) (q : Tray) : ℕ :=
  4*d.c*wall q + denRoof*w.total + 4*d.v*column q.A q.B 0 +
  4*d.t*column q.A q.B 0 - d.u*w.total

theorem FlatRecord.exact {w : FlatRecord} {d : Pitch} {q : Tray} {p k : ℕ}
    (hw : w.ok = true) (hm : w.matchesPitch d q p k = true) :
    w.units d q = d.units q p k := by
  unfold FlatRecord.ok at hw
  unfold FlatRecord.matchesPitch at hm
  have ht := of_decide_eq_true hw
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,hz⟩ := of_decide_eq_true hm
  rw [h₀,h₁,h₂,h₃,h₄,h₅,h₆] at ht
  have he : w.total = d.flat q p k := ht
  have stop : d.stop 0 = 0 := by
    unfold Pitch.stop
    rw [hz,Nat.zero_mul,Nat.zero_div]
  have zero : d.z*d.y*d.diag q p k = 0 :=
    (congrArg (fun x => x*d.y*d.diag q p k) hz).trans
      ((congrArg (fun x => x*d.diag q p k) (Nat.zero_mul d.y)).trans (Nat.zero_mul _))
  unfold FlatRecord.units Pitch.units
  rw [he,stop,zero]
  exact (congrArg (fun x : ℕ => x - d.u * d.flat q p k) (Nat.add_zero _)).symm

variable [band : Mode]
def FlatRecord.bill (w : FlatRecord) (d : Pitch) (u : Cue) (r : Ticket) (lo : ℕ) :=
  let q := u.box r r.al r.bl
  w.matchesPitch d q u.step u.num && d.good q u.step u.num &&
    costCheck lo (r.al*u.A) (r.bl*u.B) (w.units d q) (wall q)

def FlatRecord.verify (w : FlatRecord) (peak : Bool) (r : Ticket) (u : Cue) (tilt : Bool) (hi : ℕ) : Bool :=
  let lo := band.start
  easyCheck lo r || fiveCheck peak r ||
   (u.pre r lo hi && if tilt then
     let t := u.beam r lo hi
     t.check u.B && w.bill (t.pitch u.B) u r lo
    else w.bill (u.pitch r lo hi) u r lo)

theorem FlatRecord.correct {w : FlatRecord} {peak tilt : Bool} {r : Ticket} {u : Cue} {hi : ℕ}
    (hw : w.ok = true) (hv : w.verify peak r u tilt hi = true) :
    Iris71.Geo.Radial.Sea.verify peak r u tilt hi = true := by
  unfold FlatRecord.verify at hv
  unfold Iris71.Geo.Radial.Sea.verify
  rw [Bool.or_eq_true] at hv ⊢
  refine hv.imp_right ?_
  intro hn
  cases tilt <;> simp only [Bool.false_eq_true, if_false, if_true, Cue.test, Cue.tiltTest, FlatRecord.bill, Bool.and_eq_true] at hn ⊢
  · obtain ⟨hp,⟨hm,hg⟩,hc⟩ := hn
    rw [w.exact hw hm] at hc
    exact ⟨⟨hp,hg⟩,hc⟩
  · obtain ⟨hp,ht,⟨hm,hg⟩,hc⟩ := hn
    rw [w.exact hw hm] at hc
    exact ⟨⟨⟨hp,ht⟩,hg⟩,hc⟩

def flatRecord (i : ℕ) : FlatRecord := ⟨Iris71.Certificate.entry 5 0x10839cc6318a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52a9494a108420e739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ca5252842108420e739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6314a5295273210842d6b5ad6b5294a529494a5294a50839dce739ac6316b5ad6a5294a5294a5293083def7b9cd6b5ac6318c6318b5ad6b5a94a529494a5294a10842108421084210842108421084210842108420e739ce739ce739ce739ce739ce739ce739ce739ce7318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294aa5294a5294a5294a5294a529494a5294a5294a5294a5294a5294a5084210842108421084210842108421084210841ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c63318c6318c6318c6318c6318c62d6b5ad6b5ad6b5ad6b5a94a5294a5294a5294a525294a5294a5294a5294a5294a529421084210842108421084210842108421084210842108421084210841ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318ce739ce739cd6b5ad6b5ad6b5ac6318c6318c6318c6316b5ad6b5ad6b5ad6b5ad4a5294a5294a5294a5294a529294a5294a5294a5294a5294a5284210842108421084210842108421084210842108421084210841ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108424210842108420f7bdef7bdef7b9ce739ce739ad6b5ad6b5ad6b5ad6b18c6318c6318c62d6b5ad6b5ad6b5a94a5294a5294a5294a5294a525294a5294a5294a5294a5294a529421084210842108421084210841ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318a5294a5294a5294a5294a5294a421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 i,
  Iris71.Certificate.entry 3 0x2db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249236db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db76db5db248db6db6db6db6db6db6d2492492492492492491249249249249249249249249249249249b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6c9249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249248db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6da492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492449249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249 i,
  Iris71.Certificate.entry 27 0x2081850cb8800082061432e20002081850cb880a197101432e200000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c001040c00208180041030008206001040c00208180041030008206001040c0004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c000f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f850cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb8828945265128a4ca25149944a29328945265128a4ca25149944a29328945265128a4ca25149944a29328945265128a4ca25149944a29328945265128a4ca25149944a2932894526000f8c4328d510003e310ca3544000f8c4328d51195e76e32bcedc1946a88001f188003e310007c62001b5ec0036bd8006d7b0ca35441946a88328d51195e76e0ca35440000e300001c6000038c00007180000e300001c6000038c000071800007180001c6000038c000038c00007180000e300001c6000038c00007180000e300001c6000038c001b5ec0036bd8006d7b000daf6001b5ec0036bd8006d7b000daf600027000004e000009c0000138000027000004e000009c0000138000027000004e00006d7b01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f8328d510651aa20ca35441946a88328d510651aa20ca35441946a88328d510651aa20ca35441946a88328d510651aa20ca35441946a88caf3b7195e76e32bcedc6579db8328d510651aa20ca35441946a88328d51195e76e32bcedc6579db8caf3b7195e76e32bcedc6579db8caf3b7195e76e32bcedc6579db8caf3b7000b79910de798002de644379e6000788b000f11621bcf304379e621d5a3243ab46421bcf30003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c4379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79887568c90ead1921d5a3210de79887568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a32000f116001e22c003c45800788b000f116001e22c0009c080009c0000138000027000004e0000788b000f116001e22c06842380d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e21bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc43ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab464001040c002081807a49f00f493e01e927c4379e600041030a19710000f8c4328d510651aa232bcedc002de64003c45800b79910de79821bcf304379e6086f3cc0016f32002de64005bcc886f3cc10de79821bcf304379e6000b7990016f3221bcf304379e6086f3cc10de79821bcf30003c45886f3cc000f11621bcf3000a5e98014bd31954c4032a98806553100014bd300297a632a988000769f800ed3f1954c4032a98806553100014bd300297a60052f4c00a5e98014bd31954c4032a98806553100caa6201954c4032a988000769f8024b5a32b7a380092d680125ad195bd1c32b7a380092d68cade8e0024b5a0061106656f470cade8e0024b5a00496b40092d680125ad195bd1c32b7a38656f470cade8e0024b5a00496b40092d68cade8e195bd1c32b7a380092d680125ad0024b5a32b7a38656f470cade8e0024b5a00611060092d68cade8e195bd1c32b7a380092d68018441803088300496b4656f470cade8e195bd1c000365c0006cb8000d970001b2e000365c001040c00208180041030008206001040c0020818004103000365c0006cb82865c4050cb8828945261432e202865c4050cb880a197101432e202865c4050cb880a197101432e20000d970001b2e000365c0006cb8000d970001b2e000365c0006cb800208180041030008206001040c00208180041030008206001040c00208180041030008206001040c002081850cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb88000365c0006cb8000d970001b2e000365c0006cb8000d970001b2e000365c0006cb8000d970001b2e0008206001040c00208180041030008206001040c00208180041030008206001040c00208180041030008206001040c002081850cb880a197101432e202865c4050cb880a197105128a4c2865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb88000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c000071800007180041030008206001040c00208180041030008206001040c00208180041030008206001040c0004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c000013800000f980001f300003e600007cc0000f980001f300003e600007cc0000f980001f3007a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f00f493e01e927c03d24f807a49f0a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4050cb880a197101432e202865c4144a29328945265128a4ca25149944a29328945265128a4ca25149944a29328945265128a4ca25149944a29328945265128a4ca25149944a29328945265128a4ca25149944a29328945265128a4ca25149944a29328945265128a4ca25149944a29328945265128a4ca25149944a29328945265128a4ca25149944a29328945265128a4ca25149944a29328945265128a4ca25149944a29328945261432e202865c4050cb880a197101432e202865c40003e310007c62000f8c4001f188003e310007c62000f8c4001f188003e310007c621946a88328d510651aa20ca35446579db8328d510651aa20ca35441946a88328d510003e310007c62000f8c4001f188003e310007c62000f8c4001f188003e310007c62000f8c4328d510651aa20ca35441946a88328d510651aa20ca35441946a88328d510651aa20ca35441946a88001f188003e310007c62000f8c4001f188003e310007c62000f8c4001f188003e310007c62000f8c4328d510651aa20ca35441946a88328d51195e76e32bcedc1946a88328d51195e76e0ca35441946a88caf3b7195e76e32bcedc1946a88328d510651aa20ca3544000f8c4001f188003e310007c62000f8c4001f188003e310007c62000f8c4001f188003e310007c62000f8c4001f188006d7b000daf6001b5ec001f188006d7b000daf6001b5ec0036bd8006d7b000daf6001b5ec0036bd8003e31000daf6001b5ec0036bd8006d7b0007c62000f8c4328d510651aa20ca35441946a88328d510651aa20ca35446579db8328d51195e76e0ca35441946a88328d51195e76e32bcedc6579db8328d510651aa20ca35441946a88328d510651aa20ca35440000e300001c6000038c00007180000e300001c6000038c000071800007180001c6000038c000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180036bd8006d7b000daf6001b5ec0036bd8006d7b000daf6001b5ec0004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000001f300003e600007cc0000f980001f300003e600007cc0000f980036bd809a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff009a9fe01353fc026a7f804d4ff0651aa20ca35441946a88328d510651aa20ca35441946a88328d510651aa20ca35441946a88328d510651aa20ca35441946a88328d510651aa20ca35441946a88328d510651aa20ca35441946a88328d510651aa20ca35441946a88328d510651aa20ca35441946a88328d510651aa20ca35441946a88328d510651aa20ca35441946a88328d51195e76e32bcedc6579db8caf3b70651aa20ca35441946a88328d510651aa232bcedc6579db8caf3b7195e76e32bcedc6579db8caf3b7195e76e32bcedc6579db8caf3b7195e76e32bcedc6579db8caf3b7195e76e32bcedc6579db8caf3b7195e76e32bcedc6579db8caf3b7195e76e32bcedc6579db8caf3b7195e76e32bcedc6579db8caf3b7195e76e32bcedc6579db8caf3b70651aa20ca35441946a88328d510651aa20ca35446579db8328d510651aa20ca3544001e22c003c45800788b000f116002de64005bcc800788b0016f32001e22c005bcc800b7990016f3221bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de798001e22c003c45800788b000f116002de64005bcc800788b0016f32001e22c003c45800788b10de79821bcf304379e6086f3cc10de798001e22c003c45800b7990016f32002de64003c45800788b000f116001e22c4379e6086f3cc10de79821bcf304379e6086f3cc10de798001e22c003c45800788b000f116001e22c003c45800b7990016f32002de64005bcc800b7990016f32001e22c003c45800788b10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c4379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf310ead1921d5a3210de79887568c90ead1921d5a3243ab46487568c90ead19086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de798001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f116001e22c003c45800788b000f11621bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf310ead1921d5a3243ab46421bcf310ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead19086f3cc10de79821bcf310ead1921d5a3243ab46487568c84379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf30003c45800788b000f116001e22c003c45800788b000270200027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c0000138000027000004e000009c000007cc0000f980004e000009c0000138000027000001f300003e600007cc0000f980001f300003e600007cc0000f980001f300003e6000f116001e22c003c4580d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e034211c06842380d084701a108e034211c00134a000269410de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf310ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46487568c90ead1921d5a3243ab46421bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79821bcf304379e6086f3cc10de79887568c84379e60014bd300297a6003b4fc00769f8caa6201954c4032a98806553100014bd300297a6003b4fc00769f800ed3f001da7e003b4fc6553100caa6201954c4032a9880655310000ed3f001da7e0052f4c00a5e98014bd300297a6003b4fc00769f8caa6201954c4032a98806553100caa6201954c4032a988000769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc6553100caa6201954c4032a98806553100caa6201954c4032a988000769f800ed3f001da7e003b4fc00769f800ed3f00297a60052f4c00a5e98014bd300297a6003b4fc00769f8caa6201954c4032a98806553100caa6201954c4032a988000769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f1954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a9880655310000ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00134a00026940004d2832a98806553100caa6201954c4032a98806553100caa6201954c40cb0fee5961fdc8caa6201954c4032a9881961fdcb2c3fb96587f7232a98806553100caa6206587f7232a988065531032c3fb91954c40003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00134a00026940004d280009a5000134a0caa6201954c4032a98806553100caa6201954c4032a988065531032c3fb96587f7232a9881961fdcb2c3fb91954c4032a9881961fdc8caa6201954c4032a98806553100caa6201954c4032a9881961fdc8caa6201954c40003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00134a00026940004d280009a5000134a00026940004d280009a5000134a00026940004d280009a5000134a00026940004d2832a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a988065531032c3fb96587f72cb0fee5961fdcb2c3fb96587f72cb0fee5961fdcb2c3fb91954c4032a9881961fdcb2c3fb96587f72cb0fee5961fdcb2c3fb96587f72cb0fee5961fdcb2c3fb91954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a988000769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00769f800ed3f001da7e003b4fc00134a00026940004d280009a5000134a00026940004d280009a5000134a00026940004d280009a5000134a00026940004d280009a5000134a00026941954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a9881961fdcb2c3fb96587f72cb0fee5961fdcb2c3fb91954c4032a988065531032c3fb96587f72cb0fee46553100caa6206587f72cb0fee5961fdcb2c3fb96587f72cb0fee46553100caa6201954c4032a988065531032c3fb96587f72cb0fee5961fdcb2c3fb96587f7232a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a988000769f800ed3f001da7e003b4fc00769f80001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c0052f4c00a5e98014bd300297a60052f4c00769f8014bd300297a60052f4c00a5e98014bd300297a60052f4c00a5e98014bd300297a60009a5000134a00026940004d280009a5000134a00026940004d280009a5000134a00026940004d2832a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c4032a98806553100caa6201954c40cb0fee5961fdcb2c3fb96587f72cb0fee46553100caa6206587f72cb0fee5961fdcb2c3fb96587f72cb0fee5961fdc8caa6201954c40cb0fee5961fdc8caa6201954c40cb0fee46553100caa6201954c4032a98806553100caa6206587f720092d680125ad0024b5a00496b40092d68cade8e195bd1c32b7a38656f470cade8e0024b5a00496b40092d680125ad0024b5a32b7a38656f470cade8e195bd1c32b7a380092d680125ad0024b5a00496b4656f470cade8e195bd1c32b7a38656f4700125ad0024b5a00496b40092d680184418030883006110600c220c0125ad195bd1c32b7a38656f470cade8e195bd1c32b7a380092d680125ad0024b5a00496b40092d680125ad195bd1c32b7a38656f470cade8e195bd1c32b7a380092d680125ad0024b5a00496b40092d680125ad195bd1c32b7a38656f470cade8e195bd1c32b7a380092d680125ad0024b5a00496b40092d680125ad0024b5a00496b40092d680125ad195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a380092d680125ad0024b5a00496b40092d680184418024b5a00496b40092d680125ad0024b5a00496b4656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c00496b40092d680125ad0024b5a006110600c220c0125ad0024b5a00496b40092d680125ad0024b5a32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a380092d680125ad0024b5a00496b40092d680125ad00001c6000038c00007180184418030883006110600c220c018441803088300496b400c220c0184418030883006110600c220c0184418030883006110600c220c0125ad0024b5a00496b40092d680125ad0024b5a00496b40092d680125ad0024b5a00496b40092d680125ad0024b5a00496b40092d6800134a00026940004d280009a5000134a00026940004d280009a5000134a00026940004d280009a5000134a00026940004d280009a5000134a000269432b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a380092d680125ad0024b5a00496b40092d680125ad00001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6006110600c220c018441803088300496b400c220c0184418030883006110600c220c0184418030883006110600c220c0184418030883006110600c220c018441803088300611060092d680125ad0024b5a00496b40092d680125ad0024b5a00496b40092d680184418030883006110600c220c018441803088300611060009a5000134a00026940004d280009a5000134a00026940004d280009a5000134a00026940004d280009a5000134a00026940004d280009a5000134a195bd1c0061106656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f4700125ad0024b5a00496b40092d6b2c7827e58f04fcb1e09f963c13f2c7827e58f04f32b7a39963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04f32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a39963c13f2c7827e58f04fcb1e09f963c13f2c7827995bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e658f04fcb1e09e656f470cade8e195bd1c32b7a38656f4732c7827e58f04fcb1e09f963c13c0125ad0024b5a00496b40092d680125ad0024b5a00496b4656f470cade8e195bd1c32b7a38656f4732c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09e656f470cade8e0024b5a00496b40092d680125ad0024b5a00496b40092d680125ad00001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6000038c00007180000e300001c6006110600c220c0184418030883006110600c220c0184418030883006110600c220c0184418030883006110600c220c0184418030883006110600c220c0184418030883006110600c220c0184418030883006110600c220c0184418030883006110600c220c0184418030883006110600c220c01844180308830061106656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e195bd1c32b7a38656f470cade8e658f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04fcb1e09f963c13f2c7827e58f04f i,
  Iris71.Certificate.entry 20 0x120e0120e0120e0120e0120e0120e019e201c8601030010ff011560121a011d601265013340143701539015e6016d6017d701919019ca01aec00d4700d4500df800eaa00eac00f6700ffe010590113601308013c10139b014950155e0162c01757016d2017f6018df01a3a01b8901a4c01baf00d4500df800eaa00eac00f6701059011360122001308012a00139b014950155e0153d0162c016d2017f6018ea01a3a01b8901a4c01baf01d11010340110f011e90122c01314013bc014c6015cf014710158501698017740175001701018370196c01a3b01b6301b6601cc401ddd0104301113011b901264012410132a013c7014a5014bb015d3016ea017c9018af01783018c0019fc01afa01ad001bfd01c4d01db7016920169201692016920169200b4900b4901692016920171001c1b01f7900b49014ad01c51014a401c4401100014b701f9000ed500ea900fc50108e01130010cf0118c01279013650128a0133e0133e014b50159e016cb017ee0185101962018e101a1f00dfa00eac00f0900f9b010320110d010b70115a013ab014a601443015cc016e3017c2016eb01810018fb0198600d4700d4700dfa00eac00f0900f9b00f84010320110d010b70115a011e5012af013ab0129701384013d5014b5015cc016e3015c5016eb018100187201986019f701b5500e2900f0500fd00109a013630143d0154e0165e017bb016de01802018650197701acf01b4400b4900e1800ef400fbe01087010d9011bd012a001355013f00134f014280153801647017a10159f016c3017e6018480195901aaf01b2500f0c00f0c00f0c01bef011b80159a00f12013c500f49013dd01b6200cc300db000efe00f3200fdd010b3011cd0127a012e1013e00131b0144400b6f00fad00dac00f2b00fd6010ac011c20126f012d7013d5013110135f014390154a0152b00b4a00f7b00d7f00ec800efb00fa4010770114901189012340129a013950138c013f80150600d4500dda00e0000e9e00f6301027010e3011bb01268013cd013ce00e6800d0900d0f00d0f00d8e00dda00e0000e9e00f63010270100a010e3011bb012680126a01205012d0013ce00cae00f7400d5700d3700de000e6700eb700dd200edf00f8601058010970116b012150127b01374012b90136f013dc00a7a00e5c0115600d5e00cda00dd500e7100f3400f6d01032010750112e01092011660120f012740136d00c9c00c9d00c9c00c9d00d470266003074019e204328040f804bcd04f6a0767b09e0c0ac55060c4076a209e5b09e6d05d96065da06f66046cd056b005dab06f8c02f840388b01bef02f87033d8038d7049940159a01b6200efe00ec8016920446f0169204450095d2071c804e2a08b5d044cd04b4b02a1f044d704524015c201a94023ae023d80271a011cf015c301a96023b0023da0271f012060852f0851e0299f0962802dd20963e0383203823015f90451e01b550451600d3701477025fc0599600d1f014d2025dd0599601c6e01a0f0350a01c6c019e10338f00f850147901e4800f830144e01e0400d030183102a5f00e15017eb02a0b00ce300de40137801ab300de20137901a5e04d750569a06f1c0873c0dfcb0120e0241c057ee06ec8092020b4ed0f0e6168b82bd500120e0241c0241c03d5c04cea0550806b2208cd80aef70e96115e2e2aa16036dc0424304e07063d408ad20e549155dc295a70120e0241c03bea043b8052c905d1906a6007c08094ae0b99b0f147169252cfec0120e0241c02939031ea03760042e304f990669408fd70b3e60efd715f602be1d037fd043c8052e0038250421405a170774208e740b1300eade155e02a6300120e0241c02cc2030e803b1d045a80551205fa206d8107ca7094f50b9e20f73f171d92e10c038600120e01c86022f80267902e9503881042ed051f205c430698907bd3090760b4870f0a2168ae2d06d01030010ff011560121a011d601265013340143701539015e6016d6017d701919019ca01aec01c5701d5f01ea9022f8021a50231f0280e025650270a02dd202fd603612038de0431a043d60500c058a705fd40711409d2e0be5a0fc1a177552e84f00c9c00c9d00d4700d4500df800eaa00eac00f6700ffe010590113601308013c10139b014950155e0162c01757016d2017f6018df01a3a01b8901a4c01baf01d1101dfd01dd401f66020f702204020e6022260236f0254d0269b0299602bc702df70300603222034c60375a03bf7041e6047e204efe057b305da106adf0794b091520b4cb0f065158632ae3300c9c00c9d00d4700d4500df800eaa00eac00f6701059011360122001308012a00139b014950155e0153d0162c016d2017f6018ea01a3a01b8901a4c01baf01d1101dfd01dd401f66020f70223902383020e6021f10236f0254d027d60299602bc702f0103222034c60376903c55041e6047d404b0a0561905f9706b6d07a9e08f200ab7a0d55511baa1a83c34d4e010340110f011e90122c01314013bc014c6015cf014710158501698017740175001701018370196c01a3b01b6301b6601cc401ddd01efd01f1e020ac021ea023310250c021790233d02500025d6027ad029c402d8602ed103224035d603b2a03bd80422504a5504f83054e305e5d06a340796d0120e0120e0104301113011b901264012410132a013c7014a5014bb015d3016ea017c9018af01783018c0019fc01afa01ad001bfd01c4d01db701ed902001020860222602373024c9026b902589027830297c02a6c02c4a02fdd03262036ea03b7303c2204277046f404c140554705ed706abc079bc092130b3740da83123331b4733679d0169202d2409c1b0bfc10e1fc0f53708d780ebde161912c2360e07a0169202d240b6510dff40e0a70f3e90aae3157642afde0169202d24074e507fe10843a0812206750090de0f15d161692c18b0169202d24060430748e079e3083c4084f608fa908beb0ea66160552b1830169202d2405219058d205b2b0524d06a000956e0ba220f1a3169f52d25b00b4904f2f055ac058e50774400b49016920169202d2402d24057b205e58053af06621077890b4d20eb6f161b82c46d0171001c1b01f7902fc5033d903447038ac0392f03de403dcd048000670d090ab0f0aa00b49014ad01c5101fc502eac03291031300392b0366103b240409304b070533e06b60096aa0bc760f4f616f542de34014a401c4402e940363603e3603ebe01100014b701f90030220301d0310903534035d403dcc0405f048e505bf207b510b9f00f20916bcb2d87c00ed500ea900fc50108e01130010cf0118c01279013650128a0133e0133e014b50159e016cb017ee018510196201ab9018e101a1f01a8a01bb501d2b01d3501eaa020d502247023d90256c02ad902ccd032a3038160422f0439604fc00609a071fc09f761091e00dfa00eac00f0900f9b010320110d010b70115a013ab014a601443015cc016e3017c2016eb01810018fb0198601ade01b5501cb201dca01eb90201201ee00200d0210f022830233702512026ec02829029ed02a2e02b8602d6f02e9f03114033ca03a8903cca044b60461b052ba05bc70644d0765b08d240cfba10deb194dc3294b00d4700d4700dfa00eac00f0900f9b00f84010320110d010b70115a011e5012af013ab0129701384013d5014b5015cc016e3015c5016eb018100187201986019f701b5501cb201dca01eb90201201d6801ee00200d0210f022830245402512026ec02868029ed02c2202bc902d6f02fd403114034b20393d03d1c03ffe047bb04d0b0565d05fd0068b607b8f0adde0d8dc119c81a6a834cde00e2900f0500fd00109a013630143d0154e0165e017bb016de01802018650197701acf01b4401ca101db801ea601ffe01ecd01ff9020fa0226d0243d026d20284c029d102c0502e3802cfd02f5c031ba031ee0354e038c603c9c04142049560db4200b4900e1800ef400fbe01087010d9011bd012a001355013f00134f014280153801647017a10159f016c3017e6018480195901aaf01b2501c8001d9601e8301fda01ea901fd4020d30224502413024d1026a8029a302bd502e0602b3e02f85031e50323403598037ea03bb1041630497b04eeb058b00633c06f8607ec1095910d64412d671b95537437115ac12dec0e4c02ab4601e1803c310e6c1116bb1183f08c9615f382bcf701e1803c310e6c8116c31185108c0415ee12bd17076100ab8700f0c01e1801e18090d703c3103c310b3d015f5e2bda301e1803c310b36a168ca2bf0b05dd406ee600f0c01e1803c31076f60b8c81687e2d05f00f0c01e1803c31079100b8b9172cf2d33602b9402f5a033a703894047890690700f0c01e180354c049d4057ba06ba00bda417c382f8a600f0c01e1803c310577606b4b0bdd517dde2e98e011b800f0c01db40221602485024c5027df0283502a3102f35035b603ae2040fa04d1106efb0c38117f002fe2100f12013c50218f0220702478024b6027ce0282700f49013dd00f0c021b70222e024a60253b027fe028b2029a602e3f0340b03a8b040cf04b9206d740c21e17e592ff2b00cc300db000f0c00f3200fdd010b3011cd0127a012e1013e00131b014440155601667016c5017a3018610197401acb019aa01a7801ba201d1701e8b01f3a0206b021a302369023df0253d026a4028ad02b0c02d5102f950300a032270376e0371a03ba703d42041660459a04af8052dd05d1f0646a071da086580e7a01d1403a3ce00b6f00fad00dac00f2b00fd6010ac011c20126f012d7013d5013110135f014390154a0165a0152b0161a017440186d0195c0196201a2e01b5401cc501e35023a30256b0269b0284d00b4a00f7b00d7f00f0c00efb00fa4010770114901189012340129a013950138c013f80150601613016700174b018050191401a66019dc01aff01c6b01dd601f600208e022450239f02566026960284902b0102d4502f8802d68031e6034640370703cd203c1a0420c044570499c0515b05b6e063330707a084b80e6971d1f93a86000d4500dda00e0000e9e00f6301027010e3011bb01268013cd013ce014cb01596015d10177d018ba019f601af301b5801c6301d7501e0a01f9f021330216a0232d024ef0266a0293f02a7502cb202ffd03181035280355203cce047c0048180523706103066130798508f640d8b31b42a36aad00e6800d0900d0f00d0f00d8e00dda00e0000e9e00f63010270100a010e3011bb012680126a01205012d0013ce014cb01596015d1016800177d018ba019f601a0b01b5801c3701cc601e0a01f9f021330216a0232d024ef0266a0285502b0f02cb202eee03219033fa0377e03aef03f7a0462904ae7052b805a59065470702c0858a09d930ee221df4e3c12f00cae00f7400d5700d3700de000e6700eb700dd200edf00f8601058010970116b012150127b01374012b90136f013dc014e8015f301627016ff017b7018c201a1001af201c4a01d3001e7901d1b01e8f01f88020eb02113022d10248e025620274c0290702b301e0c600a7a00e5c0115600d5e00cda00dd500e7100f3400f6d01032010750112e01092011660120f012740136d0148e0155701601016f90182f017a7018e601a24019da01b3701c9301d7c01dcf01ec20201c0214502306024c60262c027940291102b3b02bcb0302003288035f2038c903b7b0415e0474004d220547c05d61068f1074e10848609c600eda81e1a13c97502d2405a490be392ccc802d2405a490be292cddd00b49016920169202d2405853100f52f05a0169202d24058291013c2dee304d1b0c3e90169202d2405a490c69e1869b2f09200b490169202d2405a070c6f1187c43073200b490169202d2404b4a0759e0cb931888c309de00b490169202d2404b29075b50cc2018a5c30e2b015b9020eb026c402ae903adf076a500b4901692030e103fd60785510fc3325d900b4901692030df03fbb078821112e32c1d00c1c00b4901b3001da501d4d0314204e04090711193e3478c00c1c00ec2015fa01d79020310205d0315304e29090fd11b5a35064008c0009f500af000cd700d2800e950119001409015e50185101ac401f48024a9028c10493809228148103da09009f200aed0118d013db0154d028a115b5b008be009f200aed00cd300d2500e920118d013db015680182701a9a01ea6027540485b095c815bc941a8b008a70097b00ba600e1000d1a00f26011e90132d0153c017d201a7101e2e02ff804d72082ca0ff09204393e24d00b8900e0d00f23011e60173010e6e008a40097800b8800e0c00d1700f22010ff01315015750175401a4a01e09021ca026e102da2048c40891710ecb242fc49040008c9009a300a9400ceb0110200b9000c2400c9a00cff00d9200e4900ec000f870101b010f401118011ff012e501305013f8014bb014b0014900157701699016e3016c0017c0019000191101a6301bb401cc201e7201f9b020cc022860243f026b2028bc027de02b7402d1602f76033bb03d0b03d020427f044ff04c420516a059fb05d8c0688e0738f0830609a9b0fe742097041e2c00cbe010c800bfb00c6f00cd300d6300e1800e9000f55010e2011c6012a9012c9013b901479014d20159d0157c0166e008a30097900a6600cb3010b900bf000c6400cc800d5800e0c00e8300f4700fab0107f010fa011df012c3012660135e01455014f2015be0159c016900160c016e3017c001900019a401aec01b8701dd501ef802023021d402385025eb027ea0273b0287502c7602eaf03248034ee038d503e750416f0467204ddd0584905ecc06d6207784089e70a2b812a34266774dfa60073f00802008dc009ca00c0700ca200caf00d5a00e0400dcc00e8600f3f00f2400fe5010800103c010db010c10117e011c30125401323014250137a0143801419014fb01616015e60170e01835018c501a1301b6001e1901f0f0206d02222023d6024a6026420265e029d102b65031ca0389703abf03cf00426c047e804b8004f56055740609706a250713c080100971c0d15b168b12262645ef000737007f9008d1009be00bf800c9300da000e5800f0f01013010e0011850119c0122b012f8013f80153c0165b017790179a018d801a160075e00816008dd009b700bd500c5400c6100d0800dae00db200e6b00f2300f1300fd30102a010f80119e0119b0122b012f70134801404013e5014c5015dd015490166801786017d00191101a5101d7101e6101fb7021630230e024640256c0255f028bc02a4402c7e031e0034800365403bb4042ed049f804eeb0597b0601506edd07ea408ff30a95e0c7da138b71a9f928cfd539a20068f00730008c10099d00a8d00c5f00d7500e9f012740144a016040161301855020a30287a0364c04d1906cd70d5690065800704008a10098800a8e00b2d00c6300cfc00e1e00fa40111301238014450177701c17025590390404a340558f06af80736a094bf0b1bd0daf11186e17f3e24d474b8180065800704008a00098700a8d00cf900e1800f860110d0126b0141a0169e0330e048c0092c659b4b0068e007fb008bf0099b00a8b00b2b00c5f00cf300e1800fa0010940124e0141d016a101c51024a003310048d3058aa073e0093b20ae190d0cf10d1615a211c71b2be195a6040169202d2505a4a0b49432ab80169202d2505a4a0b49432b2c0169202d2505a4a0b49433a8a0169202d2505a4a0b49433bf90169202d250ad1f34c3b00b490169202d250ad4234dd503a000c7e300b49016920169202d2505a4a0c8e5361ed00b490169202d2505a4a0c92c3640f00b490169202d2505a4a0f96c37cf800b490169202d2505a4a0f9f93801f00b490169202d250687e1001a3a1e000b490169202d250688d100db3a5fe009cd00ac100d1900b49010e401692032740698e1092d3cf5b008d100abf00d1700b49010e4016920324806c6f10a4a3d5620183900acf00bdf00b49011bf016920169202d2504ee60906216a2240f0b00adc00bee00d1400b49011bf0169202d2504ed4090d216d674181000de401376009a000b4900b49016920169202ca005a300a94f182024690b009ac00cf300b490169202c1b05a210aa2618593476f20067c0071b007cb0097d00b6900c8400e0b01159014a8006ce007850093c00a3500b4c00c8400e2b00e0e00e7e00f2200fee010b90115d0114201204012f7012bc013510142b0153b0164a017240170001803019470194601a8901b8c01c6901da901f39020c80288402e8b0397f0447304dce050c504f7905a1205e92065dd0732307833086d30a0820bd65151cd2a63954d12006ce007850093c00a3500b4c00c8400e2b00e0e00e7e00f2200fee010b90115d0114201204012f7012880131d013f4015010160d016e4016c1017c1019020190d01a4d01b4e01c2901d6501ef20207e021ba022ff024d7026ae0267402a4202e0f03433036cf03e25042ba0495404f810559905e9c06b450783e084e7095450a8d10c1b20dc2c18d103220468b4d0062c006c5008410090b009ed00ae200e6e00f8201006011830101d0132f0115b014aa01c81021f00250002c0d03812042c004ec40a8140c32500644008800096600a6300c6400c8c00d7900d5200de800ea400e9000f34010010100b00ff2010a5011860115f0114401207012fa012b5013870148f014900157701699016c7017c7019080196f01a6501bc901c0301d7d01ef6020240264402ba002c5e034d203e540402f04bbc04ff505ae20633606d0607fb5094450a9fe0c4f50e77511522155850069100811008e9009da00ae300c7b00da900d3d00dd200e8d00efe00fc800fc301075011530115e0114301206012f901bd401d4b01ec101fbc02121022e0085ad09b331e7d329a403fe1b82c4c0062c006c5008410090b009ed00ae300bb200c7b00da900d3400dc900e8300e6b00f0e00fd900fc301075011530115f0114401207012fa0132b0142e014b0014900157701699016eb016c8017c8019090192901a1c01b7c01bd401d4b01ec101fbc02121022e002458025b6027b3029b402ceb032c503c34043a904e9805956066cf0775d0775809b530b1c30cea61007d134a216c031e86329b1d3d3227d49400733007f6008cb009b900abf00c140124000727007e8008bc009a900aad00623006ba0076000817008dd009bb00aac00bfb011c7005a30062d006c50076c00823008ec00a9300b1100cd000e1c00f6700e08010b500f2001202010390135101244015bf0139a01756015030190401b5d01caf005a30062d006c50076c00823008ec00a9300b0800bc200cf200d6e00e0800df200e8f00f2000f0900fb20103901021010d7011ba0119c012480122b012f8012e60139e013800145b014a001588016ab01702016de017e001922018b1005a30062d006c50076c00823008ec00a9300adb00bc300cf200d6e00e0800df200e8f00f2000f0900fb20103901021010d7011ba0119b012470122b012f70134401326013fd0150b014c1014a101589016ac01703016df017e10192301925005a30062d006c50076c00824008ec00a9300adc00bc300cf200d6e00e0800df200e8f00f2000f0900fb20103901021010d7011ba0114301206012f90133c0131e013f601503014c1014a101589016ac01703016df017e10192301926 i,
  Iris71.Certificate.entry 10 0x2b4ad2b4ad2b4ad5ad6b05c1705c1705c1705c1705c1705c1705c1705ca328cab2ccb32f4c3324d31dc771dc771dc771dc771dc771dc771dc7728cab2ccb32f4c934cdd3a4e53bcfb4150343d15455154551545515454c7344db37ce93c4ff42cfb41d15455154551545515455154551531cd1364e137ceb3ccfd3f50b4551545515455154551545515454d735cd735cd71ac6b35cd75c5c37146b52dc552dc54454d7142d0b42d0b42d0b42d0b4170b42d05c1705c1705c1705c1705cab2ccb92fcc7344cd354771dc771dc771dc771dc771dca328cab2ccb92fcbf31cd1334d536ce53c4e33bcf33f50b45d0b465274ad394f54f2b4b9304cb3b4f74151148d174952b4dd475346b2b4b7304cb33cd9394ed3d4ed3dd034452142517495294d54752c8f23c8f6fd1d56cf34f4f54fdb7334a72dcbb30ccd364e339cf33a4f92dcfb29cb930ccd364e139cf33a4ed3dd0540cb53e4a52d4b72fcc934cd737ce33bcef3d50128ca92acb32f4c533c771dc771dce727ca1284a72a4ab2ccbd314c533cd9384e1374e73cccb3e4a328cab2c4b52a4b72fcc932cd5374e33bce53b4f32a4e745ca3274a92c4bb2f4c7324d332cd5374e13b49b26c9b26ca396d6b5adc5715c5715f57d5f57d5f57d5f589e2789e2789e2789e5b96dbf96e5b96dcb56db72dcb535d8935d896a5cb72dcb7d5f57d5f57d55d6ae2789e274755d6ae2789e27485595656f5bd6f5bd89625616a5a96a4d5525cb72cd353dcb72dc7685f571d9f7d4f9525e53e545784d151e6538ce3994cf37ce36b4df38ce95ad6b5ad6b5acad35d6b5acf15ad6b5ad6b2b4d735d6b5ad6b5ad6b5ad6b5ad6b5556b5ad6b5ad155ad6b2b4d74856b5ad6b5ad6b5ad6b5ad6b5acad35d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b2b4d75acd735d6b5ad6b5ad6b37d6b5ad6b5ad6b2b56b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b05c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1702c9b26ca328cab2ccb32f4c3324d31dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc310c4310c4310c4310c4310c49b26ca328cab2ccb32f4c934cdd3a4e53bcfb4150343d154551545515455154551545515455154551545515455154551545515455154551545515455154551545515455154551531cd136cdf3a4f13fd0b3ed07455154551545515455154551545515455154551545515455154551537d154551545515455154551545515455152b4ad31cd1364e137ceb3ccfd3f50b455154551545515455154551545515455154551545515454df455154551537d15455154551535d1545515455154551545515454d7435c5715c5715c5715c5715c535d0d715c5715c5715c5714d7435c5715c5715c5715c5715c535d0d715c5715c5715c5715c5715c535d0d715c5715c57157d715c5715c51adc5715c57146b35cd74350d715c5715c5715c5715c57157170dc5715c5715c5715c5715c5715c57146b52dc5715c5715c5715c5714db38dc5715c5715c5715c552dc5715c5715c54454d715c5715c5715c5715c5715c5715c5715c57142d0b42d0b42d0b42d0b4170b42d05c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c172acb32e4bf31cd1334d51dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc770c4310c4310c4310c43128ca32acb32e4bf2fcc7344cd354db394f138cef3ccfd42d1742d1949d2b4e53d53d5956559565595655956559565595655956559565595655956559565595655956559565595655956559564ad2e4c132ced3dd054452345d254ad3751d4d5655956559565595655956559565595655956559565595655956559565591acad2dcc132ccf364e53b4f53b4f740d114850945d254a53551d4b56559565595655956559565595655956559565595655956559565595655956559565595655956559565cb72dcb72d11445cb72dcb72dcb72d11445cb72dcb72dcb72df57d48f47d1f7d5294a5f57d5f547d297d5f57d62789c8f47d4789e2789e2723d1f51e2789e2789e5b96e5b96e5b96c8f47e5b96e5b96e5b96e5b23d1f5965b96e5b96e5b4748f776239264d96e5b96e5b96e5b96e5b96e5b96e5b3cd3d866219264d96e5b3d53f23e1d88e4b9565b96e5b96e5b96e5b96e5b96e5b96ccd29c8f2ecc3334d938ce73cce93e50544d174852b4dd474e543545635d57d6359b6c5b771dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb72cb73eca72e4c3334d9384e73cce93b4f74151140d0f4752b4dd375054f57d716cdc972dcb2d4f92948f2dcbf324d335cdf38cef3bcf54050f44d1d4953350d3d52d5b5b57f635a36cdc972dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb28ca92acb32f4c533c771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc771dc770c4311dc771dc770c4310c4310c4310c4310c43139c9f284a129ca92acb32f4c5314cf364e1384dd39cf33fd0942d1347d2f4f53f53d5957d6f60d95665ad70dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb32cf928ca32acb12d4a92dcbf324cb354dd38cef394ed3ccff4350f465234bd3f525595957558d7560593655a96fdc972dcb72dcb2a4e745ca3274a92c4bb2f4c7324d332cd5374e13b4fb4150d46527485314fd3d5355d5a56d5dd8965dab705cb72dcb72dcb64dcb72dcb72dcb72dcb72dcb72dcb72dcb72dcb72ce93a589624e93a5896246b35cd73eda96a5a935cfb6a5a96a51b72cd74451172dcb72c6b35d1172dcb72dcb1acd74a5f57d5f57d5f51acd74a5f57d5f57d5f55760f89e2789e271acd789e2789e2789c6b35e2789e2789e2730c6b6cddb75665996659966530ced585d98160799665996659948d284af33ca12ccd73d50b4a5475fdbf7c60d75dd775ca12bcd73cd057c60d234a12bccf284b335cf341527515777860d8360d8348b264bb384a12e4db3ad0348d435c64975dd775dd775cb9384b936d1b95c8b264b9384a12e4d13a507475415bd9d76e2d95e5795e5795c8d26cab33d112349526c9f29caf2d4bf314cf344dd39ce93d4fd3f4fb41d1545d1748d314cd4354d5f5d583645a56edd97c5e784e2790e7775dd775dd775dd775dd775dd775dd775dd775ccd434932649d294ad2ccbb33cd9394e53c4fb3fd0941d1322c9929ccd434932649d28cad2c4bb2fccb33cdb394e13b4f94050b425154351748d314e5495456d5ed89675b173de777def87e3b99687ac6b1ac6b1ac675ac6b1ac6b1ac6b1ac6b11d48123c9d3049b26ca32aca92ccbb2e4c332cc733ccd35cd9384eb3dcef3dcf54050f42d1b4a52f4c54f5bd7b635a16d5bf74dd57fe1175dd775dd775dd775dd775dd775dd775dd775dd775dd71d48123c9d3049b29caf2e4c533cd735cdf3a4f540d1147d214bd3f1dc8323c9d2fc9725c9f29ca72c4b92e4c131ccf35cd737ce93b4f53ccff42d0544d1f48d33505675cd8365dad6f5c9725f18161f98681a5eb1ac6b1ac6b1ac6b1ac6b1ac6b1ac6b1ac6b11a4732349b2a41705c1705c1705c1705c1705c1705c1705c671c48b264a92249727cad2fcd137cf947d57725d775dd775dd775dd775dd775dd775c671c48b264a927cad2fcd1384f74566fac6b1ac4692048d26ca92249727cad2fccb384f74555b6fe6fac6b1ac6b1ac6b1ac6b1ac6b1ac4cd334cd33559334cd334cd564d736cdb36d6f35cdb36cdb5bcd73a5896246b35ce9625896a5a91acd735cfb3eda96a46b35cfb3eda96a46b35d11445cb72c6b35d11445cb72c6b35d297d5f57d46b35d297d5f57d49d2b4d31ad0f35e2789e2789c8f2b4d31ad0f35e2789e2789d852b4bf1ad1d35cd75ae6599665994af2fcd31ad1d35d6b996659966537d3926c6b1acd735eb1ac6b1ac6b126cd11acd7ac6b1ac6b1ac4691cc7d264b73241705c171b479254a52d4c92b4ad2c4b930ccd354d3374e9394ed3dd034451b465254d5355155156d6b5f59175dd775dd775dd775dd775dd775dd775dd775dd775dd71b479254a52d4c92b4ad2c4b930ccd354d3374e938ce93d5014351945d234c5335054d565675ed8d675ab70dd9756058ce5795e5795e5795e5795e5795e5795e5795e5795e5795c631b4852449f2bc1705c1705c1705c1705c1705c1705c1705c1705c171948925ca731c99294a32acb32ccbb314c530ccb35cd534cdd3a4e53bcfb3ed074551748d334dd4354d575a57b625d375dd775dd775dd775dd775dd775dd775dd775dd775c6b20c8f27caf264a728ca92ccb7304c1324d5354d3374e9555675dd83655abaeebbaeebbaeebb18c6d2149127caf2f49929ca12a4b12c4b930cc1324d5354d3374e93acf73f4fb41d154651748d334cd3f5455559d7760d956adbd735e57f6259aebbaeebbaeebbaed2daeebbaeebbaeebbaeebbaeebb1d4812349d2b4c3494731fc8d26cab18c6d1dc8323c9d2acc14745b18c6d1dc8323cab2cc1705c1705c1705c1705c1705c1705c1705c1705c1716c631b47720c8f2acb12f49f294ad2acb32e4b9304c7314cf364d737cdf3a4e73c4ef3e4fd41d1546517495334b45b18c6d1dc8323cab2bcbd27ca52b4ab2ccb92e4c131cc533cd935cdf37ce93aceb3d5013f4fd41d1546517495334cc5b18c6d1dc8323cab2bcbd27ca52b4ab2ccb92e4c131cc533cd934cdd3a4eb3acf5404fd3f5074551945d2554d33 i,
  Iris71.Certificate.entry 6 0x6db6db6db41055555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b6db6db6db6db41041b41041041041555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b55555555555555555555555555555555b6db41041041041041555555555555555541055555555555555555555041555555555555555555555555555555555555055555555555555555555555555041555555555555555555555555541041555555555555555555555555555541041041041041041041041041041041041041042a4105556d06d04104104104104104104104104104104104104104104104104104104104104104104104104104104104d041b41041641059d41041041b6d04184104106db6d04104104104104504104154106db51041041041041041b6d04104104104104104104104104104104106db41b6d04104106904104106d0410410410410410410410555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c155555555555555555556db55555555555555555555555555555555555555555556e5555556955555556d555555555555555b6d04104104104106db41041041041b6d04104104104106db4104104104104106db4104104134104106d041041b6db6db41041041041041041041041041041041041b4104104104104218104104104104104104104104104104104104104104104155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556d555555555555555555555555555555555555555555555555555555555555555555555555555555555041041b6d041041041b6d041041041041b6db41b6d04106db41041041b6db4104106db6d041041041041041b6d04104104106db6d041041041b4104104104104104104104104104104104104106d041041041041041041041041055b55555555555555555555555555555555555555555555555555555555555555555555555555041555555555555555555555555555555555555555541055b5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554155555555555555555555555555555555555555555555555555555555555555555555555555555555554105555555555555555555555555555555555555555555555555555555555554104155555555555555555555555555555555555555555555555555555557d555555555555555555555555b6d041b6d041b6db6d04106db41041a41b6db41041b6db4104106db6d04104106db6d04104104104104106db41041041b6d041041041b41041041041041041041041041041041041555555555555555555555041555555541041055555555555555555555041041555555555555555555555041555555041041555555555555555555555555041041055555555555555555555555555555555555555555555555555555555555555555555555555555555555041555555555555555555555555541041041555555555555555555555555555555555555555555555555555555555555555556455555555555541041041555555555555555555555555555555555555555559555555555555555555555555555555555555555555541041041555555555555555555555555541041041555555555555555555555555555555555555555555555555555555555555555555555555555555555541041041555555555555555555555041041055555555555555555555555555555555555041041055555555555555555041041055555555555555555555555555555555555b6db6d06db6db41b6db6d06db6db41b6d041b6db4104106db6db6d041b6db6d041b6db6d041b6db6d041b6db41041b6db4104104106d06d04104104106d06d04104104106d06db6d04104104106d06db41041041041b6db6d04104104106db4104104104104104155554104104105555555555555555555555555555555555555555555555555555555555555555554104104105555555555555555555555555555555555555555555555555555555555555555555555555555504104104155555555555555555555555554104104155555555555555555555555555555555555555555555555555555555555555555555555555504104105555555555555555555555555555555555555554104104104155555555555555555555555555555555555555555555555555555555555555555555715555555555555554104104104104104104104104104104104104104104155555555555555555555555554104104104104155555555555555555555555555555555555555555504104104104105555555555555555555555555555555555555555555504104104104105555555555555555555555555555555555555554d5 i,
  decide (Iris71.Certificate.entry 1 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff i = 1),
  Iris71.Certificate.entry 107 0xd716dc0315aabfd4bedd80002388e4ba3fb384fbc20e4b58000003691d9a8419d0d8ab01d20000905a27ef2da412499fd7392000000dd77f13ef73dac80c20b800024a42f3d571e84290ddd51380007658c6484913a53c588917000010b39fdcbe1a755c69a3fd4000000000f21b8749c7834ef66a800000001fd4b62922f2644aa5e0000000040fab914fbc1584cb3e0000000087e53bd804ae0c02dec000000010babebbf1a5821bc8f80000000228ab2411a97d29ace8000000004837ef0209339a0d4e200000000984828857f3bece5f9800000001403163ff01caa5e19a0000000029558900bb4b0fc378f00000000564d8d7bb2e4e9c783e00000000b463e369fc47e6d9518000000017c495d7d918bfa0d2a0000000030e04937f86e8d0974b000000006624e7a3a466f920ef200000047b1c70520f37481c0e100000008f427c3fe70a725eb833000000135b86b2bca876d9d456e00000029a17c8ae966bc5c0b0560000005353da2266d3885df4464000000b304914ea61b592af5e880000017a268191ea0f500b09a100000030c9e1b5785bc7e7dd5bc00000068ff4070c4d16924ae80c0000001706e1ae8e5242ee59338000000301752dfa909cbaa906600000005f58627d3c60fe1d9d780000000c9b4040f2a76b3d24bc80000001a51d6143b436e8f7c30800000036e86fefcc494686482300000007466c8aaf274e44ed6400000000e2f1ba874d07981915340000001df9d3784934ad8f768480000003e8489597d5a60026158000000084ada14b11ae9572354a0000001181d0cdff2c516a9b9780000002144c7ddf625d93099818000000467264d9078a924630080000046ede1708cc2f12de4b2dc00000999f1969e3cf589b505dd0000014af10021118583de4b226800002966b4bcd2ff6cf30f959f000005917f5c3a5122739a08a1a00000c2a3a39e5fa7ff0bbfdac800001a395d4a5371c9e22e487e80000387bae8ecb4a62885681360000078ff47e96125963ba4a9be00000eac8c62fcae5af1b6f238400001f8650be8d5bd84b58405280000436451575bb349738ff411000008dc55f2071d57f80cdd05600001193f92d939dd60782034c80000253bbaf0d17be4d530ebd6800004d5a87fc211aa9f7ea30bd00000a4e0e4b79007276f971ba2000015ac165180b50ebf3d255d400002e4538bdfbbf062bff75c2800006260144a249206fb256a7800000b9b56590000e4a8c08171e000018c2606c7133f991bdd631800003499ed99e101684803677000001fc9b8b6139e9acf2ca41710000448ae9407fcce6964772272000093086c4a44bbbfaf138260c00012c320b525bbcc8094890530000282f73de8c12f2bf6988fb80000543b760696807bb9000cd430000b4b4d30666e3baf17ef2540000181d378dd7ba02225f08ccc00002c32b52ee8c63ccbbae57eb00005ec0ae0f1ad8c5db10af8480000ca2b90fc1dff9dbb05f8da00001a8a4dcaf2c8c1d13d9c97a000034aa4a62721a44d686b8d8000006781f77f85e212833fe914a0000dd51f85d06b309ccf3c174c0001d7286331b0b7964ed1efa600003d485f4e0e049bde981fea700008165125bf895b22c7328fde000102ed951e6cfdce9ce27cc380002262847a5b5c4788646a24200004802e6548a37c7736f13631000100d960f97a2475dabfd89be0002279ee766a5a405ee6d99af400048c16ea00498363390973c40000995fd7b5464973cc4bd176700012f86fd4dd6bfda31fb2151200028a03353c49b67dbaedec0a000054e094a0e561ee950c5c1ff0000b405a382d679693dd1818eb00016a15563a7c89a1a453f4e6a000307fd8a521c1a4209629288400067750d868d3ec94067eb25c8000d940cb9226218361bb2451c0001c7d5211c567f638dae520d400035807fbb19d6c70df5005fb8000725a2a45448fb5df5d96e9b8000f35acbce873ffba076d25830001fe42d27bc77043034f251120003f4bbb9d02b6ac1a20d29c1c0008591af37f93182ce58fce4000010ed8da9b158ee93a4c6ab9000023f428c22f637d193b4ed2a4000000934cc3c9d5a152ccdbb60000205009736a49a7aa0a0a9a4000000258b14a736e57f9841be5000083f4a91e2b5767e93d359f7000000990be16fe18aa9f5323c80000baa47aa1278d376fc9cf9e00005dac46653ce564dd318e5e400021cb3150ce368d90a55dfa1600010d5258dd5b106254a481abc00000140923b8da54d8138e8ca00000033da5f5713042f95c82dc000000778240ef2e92735731a480000006360e4f05b9047d4155bc000001f6fcdd85e3ea31cfccb60000005fd6b80027422ecdcda34000078f198b86ed4100b112996000017300e7e7679040c7995a7c000016b57884d958a5797664e3c0000f40ec9ba091d958488284a40000d595742265f9dcd163ddc000000000197d61134dbde5f19090000000032571ed7ff4c3f3f60a000000006ceea860f615960676400000000e58b6d2fcc4a35ebaa000000001ddeabbc81c989a517a000000003a54982e9f9e9d3e46e000000007a26fcc665be72b5838000000010213a0cd64f1bb903a800000000930270495afc615a9d0000000040c4217a72abe53a9900000000086c31e03b4ae49255900000000048e8dea075cd22c1b80000000009d438a6aa47102710d00000000148bfd912b048581b20000000002b63e4fc752729c1bfc000000005b388d499d8b1dd780000000000b97692462e71bd6ec10000000018396ef02744100a1f8000000002f76e75e413212e73c40000000063c80b19f9b90d76cd80000008e31a1f6528581a514a9000000132fab499be7a839987ba00000027dd18b2412c998a9881c00000054759802c36b71f75fac0000000b2cd3968aeccb86f9c550000001829b204284cd42a80bc60000002ee59aa2da8f0bb6697e40000006338588f653d35a7aebe80000000c7138a2fcbbc7b321eb00000001a544b9570d65fe44c0c00000003384d5894341515f0e0c00000007016097a8789ffd57b600000000ed04f6cd202c222222300000001ee936fd90a020f16f4400000003b58d139e07b262474ac00000007d7098b6df0ac5263980000000105b367b4b58b215d53b000000021833e97e2ff65663dcc00000020c1ceaee4f3f0d723c24000005f7b3b491b222ed59d1ac800000cf7cadab8998309a7e14e000001c07559b3ab978f88d89c0000003a4519db253156335676fc000007b915003b29584fc35722800000f4e76f2f05003c24554b60000020ba815ff34ba1c244d7300000046da839fc2efd99e261f6c000008973960fe6c84001e82a680000123117885870051f9b74ea80000261f0d8a1b84cfe690e44e0000051550634e397f742f45eac00000af7a05e058c12e7b112e500000142e76637c26b08c592c69000002b5f29db7466d807930c1c0000058cfac2a853754612fdfac00000bd1c2bb2eb75f20d8732600000196fe21306f43f7ba0be5400000367cea57e7cecf89fc92c20000065911e2bc9abbf787683fc00000da5d1f8424f3080ea9b50000001d32d9d8c0f01b91572f46000003bac26d18becc120a290ec000007e87c6c910f228a0fee8460000102f37d114d8b1e74ffd908000022a5fb348165794c87c9370000115755388c5e079415dbddc0000261781d89c9ab8a46133594000052994d3c0b126426c0e3b540000b226aacb0e91b6e684a59a00001c21962a27ed6be96fbacd600003be9f086b1021fe16dd733c0000810795c3f5a604b7f93c3d40001147f44a933beb4dcc545a180002587bd953a991a6adb08c8a0000474ca4022f6a0f0ad0113400000988af96789b11ce04954864000137d5b3cfd0bfb7ee84562f0000295153cb5024549f00f67120000588293019b6fbeb9d924e640000b5041255caa120d86676edc00005f8e8b2574de77a935b9580000451a4f8946ef5c0f2b46b7f000097e1c808f2799d2a7007f8800014958531404d60033325cddc0002c6606164e30f1a78047e45000016c72350a259ca3b68308ae000031465494f404710fa5471a400006a08fed36eb2af6b71cfb5c0000e01cf72bdce19732d8b81400001d4f66880e6b3151860121f0000e09077d8f572a70d3d37a840001de4d0bf8052770ff2f8bfb000040637241cca2ccf1d881bcc000089fdd187ee4f9bb6027682000012b9d1b9032896908d08a28400021117e116e3065e95956dcf0000471c390c26c0afca9e62ab10000982a9bf90cc837e95e53f990001370b327fb02290050738e9a000293811a351b5b89a259cc700000584cac08c27cd9cd04817750000b4a5c4ada208636f04db97e0000004504747967b8ff3c900bd000067a9d9dbd1a97c8d4129a8a00000118b449f0a0959e9c9440c000425d457490838bf0da0125f0000003bd9c7557277e19145d96000000a1538b5cc2928c9445d9c0000d6cfcca384721b48c157720000293f1ca871b34899bcbab490000dc79f8644b468600a5d3a5600029ab2cd495942c2febae39c4000212dd073cf81c9473a119e180000011eaf1053aae19aa4c767000000284647b8d7af8a89e4dc10000005d7e2725e13071315b496000000bf18e127628b8a22fdac40000019999434284d2df6b5fad000000379070639428578f586710000007ade04b7122d51c41d8f4000001045c7f3d298e895610e380000021a4f4046b2091cd1e9e480000048c8addbdf7116632005c00000089109bcd741b702ef54bc0000012bd406512d9217d50517c000111fdc304914116016d317500003a3c0c3050286e3338b9d7600005ce7e2a4c043a5720df8f6c0000dcc980733494bc672b07c1c0001d9d234524330cc72dc761c4000406065155e392dca03226de00008e6ecc909a0eaa42dd9b68d00012e319acd7f417ebfaca32040002716a9a2a1ee663129909da800054ac7f7f992fd09c9abdeff00009f4e16a1c4f4d54abdee808000146932cba94badc0e8b700740002ba120eec34600e03a4dc8280005e613a6aeff95a0216d5fa08000bb2258204b10f1f65f03b340002199fec3ab3622478f635ea00007270de931ae653357bca8330000b65a02078595acf83c9086e000069cab159c9f5519d558b21d000363cc343f62747d1f9a9834c000746dc5afd6066145a217a2f8000fd1ecffe980934c461cbbdb0002236146b13a9de349bba3c9e0004601cf382d98f6a6f6f190c400094910d567f84515742ad1198001337127422f4a6306ab8708d80029a32ad4b083bf421dd14fd4000530aea4dcd57d24c27087734000aba8fad60daca3e062c32eec001737dffa803f175cf2e44b1a0000004d99bdb1ffffee543abe4000000a6b8a0da4338d6c26d75c0000015363d487bfb72232eb328000002d8dc19aacc95c10d67ac0000006313c288b0ba71cbef3d2000000d65b3a8aee7fb963aa7500000003b9a5d171eaa9073c95f80000002e2b6c8ab305eeb32bf50000000608a47c4d2878106e3100000000d26b0ce2d3c4c767b18c0000001a4eef75649dc52f69d10000002c760b4e6cfb965fe23260000004b51a598a626322c0345600000097152d5b97d3ec69e5944000021a84e02e1c8df186631f48000047b6d664a1c711903422770000094c87350ec71391e5fceb2000012ef480dc3ccd937d84396c000028b54b5a59973652ca101f0000058a823cfb1d012dd34110900000c00f45db15bba03fb23cd8000017bb4efb05ca9fee31337280000339ea6b0326e7ef5bdfb7e800006faea280fa2bdc3f5a26b000000ed1bd0314bd01d194f5b1600001da89ad69eca6e1687989fc0000394df328e77f3e9232376e800007ab9fca2d7363f02b13817000010a18aee055c6018dacc2cc0000a5d8ffc2cdef268e8ac2bf00001ceab06c592110586d6e15500002d38d541134cf1b7c40a63000005900a046daa365aeefa00c00000c152e0ad8871a785279673e00019bab5fc25333229cd59e1f800035567e3385523f1c31d03cc000060068d68220032d2c04b9550000d92381b34d95b5fcb4b44040001d24ed714dbe6a0bd5aceb480003f6e64ac10370db5f7b7883800081fedc509ebad08cd51332e000119547751181ae8cdc334a380002557528ebe64e7e0b99b8c080004d51963ccca4e849b3b48c20000a7ae938049d6bf70b4690ea00013bbc0f6f03df52f02b1eacc00029db07e74a5ba48e8c2feaf800056994265b44b2f9bd4cf17a8000eec82da1ca58eb048c92d04000335636cc8228b3ff3b053bd80008bf404c5771ee35f5713a470000b60d674bc6cb8dbabe7b0ba80015483351aa7f0eaec5bbf8e600030391dcf043730e4eb086b4800067b105782018871e97ea4758000e1ea5d0b1bed3ba400eb40e8001ced8e659e8180416ccc26120003ead593f9f8c0a4db662dc3800080af1d2119301af03a7741b000113f4af60f49b2659157bce08002088442200656d16f3c267b30004669b212edb1cbc3891ff9e6000957ef9d57ad5c55ab70ba6a800135786fda356e9ec8792b85e00029f4066211935c9766861ae20000004239973e62adaeb1f50c000000084837f0aa787348bbcf68000020bae40038f2f91d64cf7e00000417e074628d9a07e96d15a000008dfd43bf05ceceb34143c0000653435167e108a98d4a55770000005b524782f7ecfc6f6986200007718b9faf4a7cf21613c9b4000002347faa638bfef4d1a41600007a06ed534fcc6740c90261800012117c62a3c547b02f65749000098a4d8c8a01dc522d6d893e000000db44477a3fb9f3ef838ad8000017e2b479ac8cb276d696530000051362344a2dbd08fc18086000434c37d7704b92193deb1534000a7514d619b8b15f9f43c73c8001c58474c143003b6b7e2827300038b74a737722e67d714e914e0000058befe68a8e85579007ca400000c26dd14d0ddac2115bf70800001abfb7c055dcfba845088900018edf114d3d3a368c29e17fa0003e4e625baf9ede9a6cfb3e14000878d00bfd6492bfe94cf7a6800147225a1fef27726cd1d79250000015843e7b0f6198240ead2a0000034afb0e236a513474864b400021647108af5acfc42c2b56780008332607f7d729a76ede9e59000122af12ce4bb69cb9c71500e000286dba00ac2e076a632d12e40006c0de36735140c27a3ab9ad4000002886eba9851d88525f61b0000857d6f859f11add799a0bc20000005da6a3d1a7bc3933a32280000d3e9a44170da44507e6f8f8000007301e6807b87f65ea6f580000036dc0425308e8a09f28cd000011d19af8c15116d91b7d1128000882964fcf435c463006aeb5000299446343cdcbd835934118e40000697570e349c3d83d2376dc000008c83a19c7987fc742d8b2000146285459ef3dc9d90fe9eb60000016c94ae5c6379ef4eac19f0000032670168c515d86942d9de0002d33e843879bedd58b6736fc000a09689531e7f49301c82502800142c196360f87242fcb09599400000f4dc189501472bb04749800000292a80ae12d076ae1fa5b0000007b314f0ac6ebc22778f00000000f7dab73762ef17f8a7e200000022a0de6d2f93d6169d53800000ddb4a359d457a139c65c37000025ffccbf41bd3ef33e596be0000666e0044cab5f53493aef0c0001332f0d3d9b3c29ab694dc8800026a0c46df9737e5380919130000566c8e4cdac4337a4fbbc880000004243f99bd65fc2be8468400000c55ad9c3807ea9fdeeed91001132d094e1aa98cbc133c9ecf00000e8c9f3ea996e4154e01574000076389d7a8216644271282dc002d671b5be370369481c0dd418014a417f697595a6789e772837000015a80d340a6256a6f1afa34001e3304abaff3eed7f2da7b27000001bbfd3df9ad5dc20a865620000132cf3d224f1c321ee1f174000696402f4d2727bf3d713b94800286706cc81beaa67845d5679000000c8569cddde3104b95eee600000336a0b379896c1b34b173400000f2de9336ce657ed3750200000051f9b334e84fedcc0147c4000089912c2173936c8f3059f3200024cdb49edb54fff230e1fbd4000a8fcd3004b7afab42e5c7940003955d0a5284ae98735bbb8a0000002b6e3c9cf38afe4a37dd08000004c9c878140db12ba2744ec00001821ffd286937cd49cb9fec000f28aa4e390ce9a1282236e40001a77dee950303bd799b218da0008299208456611ca6819822f400000449006264f59f500c320e800000d9e9f75a0071a6bbb577d0000031a0ee69bcebd6df191ba680017d6b3decf177324ae3f89740004af238391561f040ffaf31f80011200eabe1d854c3bc90a464400000cd20777e2f7743af0833e00000613f8453bff6e6ceced90c000014afc3cd117b454e08c115000052184431d4ac486e79776cf0001922253cf2305d238019a9af00072c2bc01b4fcf18edc8ad74400000333954262fe5b0595a9d38000009b38bc09180beeb2f7cd30000022f8ca538b09361d0131670000058d64e0e80ea005bdb743c00028ba0c916b7812964ec80ee80009343cef911f1d9b0297c3dc8001e63c2a63ab8adf391ed67780000006e8c2841dd6b5c4bdb1ac000000f8c42a196b40ec96af2a800000285da7da6540e53b8dd9900000062fb71dbcf6d9e75fe3b20000014bf408e5d64d5c583175c0000006bca23ab6f213a32b90e000000200571f8026323ce069d1800000aae7ad072e6b5be7ea58e000001b3e24dc3fcdf3ba561dac000004877017e75eafd091c757c00000b529ab2b5ce48bb06566d000001e5c585a458de813eb53ee0000021b1f1a806d40ac26ba1440000083ce099d4099d76364640800011cd5b980ed6f0abdc3a975400055b59e406a38279b4f37a428002b0e0f708bd7204544b392f6000270757de5abad0177048596800063ace6dbd22932e0e374f290000dde9d871e4bc8e3a3fb5a8a000236b1d3296169e61deb87c640005e433fddbdc71168bc75cf28000ebf278b660722f5104ba61300027a4351d7a6dd1dd6ac18b0e00077dd93b36296e2f1c457b7c4001d65fc1698b63906f869ea208000001365abd2935ee13ad73650000002f997c1e9914223f6ca1a000000715240cd2cdc5fa1f389400000125ccf6b5b1dd8a80cd8980000033bd5b2baa068b7383fc7000000acd3326047c3c6336201f00000207b168dba7796b294710c000007e884dae317926479bff28000000dac26500ce5dfd84662400000041337c1ea05157682c1b1000000e674c3a56f228692a76880000020f277871e87e2e4e4ce480000051b7b7b94a35a8451caaf000000b918b6b7ab655da0b211e000001a9f884f471f5035b416e4000003e849cb3669ff589639d480000096ec40838d1281808ae8d0000017b6861ad53b0955bbb136000003e0b0f746f0e9dbb5b928c00000bb07fc50531042c17836b800002eedd8f2c85162dbc0550100002427fc2d2218d133eccdd1b8000aeb7df77d6ed20525e73e07000198639fc784c2f943368f1680003f64679101a5e9983f860b300008e4bb24fc9cbfc25fa22b6e00015dfcbecc3d8ef06ce193fa400034c6436a8d9b353f10c743680008a2f94a0d205ff4cce0546f000189925e5272248d12a4cd2420003dffc4f69c7979357597ec6c000a6900bbb2d91882b4e654908001eb87256b0def16f6a2705b70007bb4b7ee5e3f964d61ba420a00000050af687d5c184707e535c000000c6579ab2f77280c983128000001eb530f30ad7b5576101500000028770e08ae6d31cd516ce00000060805b25d9dbd5bee1a740000010c4802d6032a4644248d8000002cf73371109507dbed4290000006c1c6b453fd8655d49cba0000010eab605c5b7300f3da4d4000002d22b40dc19e9cfe739e08000008434aeeddea9294728e150000021000b23fba260aa3f366a000000377c20aaaf9e61a8d68b000000109705134ef719cd12befc000002a89f26057902283184bb0000005db970eacfd60631228df000000e71a1a2654ded326600ae00000229b3371049865959145380000055b9beac57966c35bec5b000000c2151214283e082b248f6000001bf9adc9940a47859f6e240000040109ae3d143623309bfa80000099d976b4e9ef8fc01ca1b80000183739ede5402de41ec9f60000040ddb56acbe005ce57169400000c3674d07f8881e5be585c800003102fda20ca17e66322c2f00009403190cc08dffb5822bbf20000496a82544d078220424ce9900010cd64956d51a04ae5b8aca80002af445b9c01de189bf5a06900006012ead9ce73d3d243f14460000ef33998edf93d65459ed9ec0009514c5ffe4fbb662634f9548000594f9d27aea840bc53ece6b0000de3253625dd4f37d0471c1a0001f840c48d9bf3302e4cb2b9c00048a8a96d73b97d0416811e18000abd905e878824cd53c0998700019391104e9650846c37ae3ea0003f8679c08146a487434f913c000aaa520505bd655ca7bdbcf68002036e0709f3999de9a4f1aa500081a8daf3994b72cfd81d3ad6000000003c95a9c6a69f0685358000000007f71c60c7491eab4f6c000000010429e4ebad71bff94900000000220181c43742b07cdd60000000042fb272465968588624000000008a4c12de7846d3314040000000121250abb3f3561b79800000000261b214a9e8f7001a1300000000501f611fd77bf36d8aa00000000a57d585acd5ce914488000000015987c90caf6d73b409000000002d2397b8f9a1fe161b3000000005f28a4f14abe1a5b86a00000000c3aeeadc4b84d848e180000000198f2fdcc7ab813c4f40000000035dea6539fa75f03633000000006fbdb358cb668a7387600000000e97c676d750893f6f140000000215d8b96297133e5cba00000000402960e026077d45c4100000000860d8355c90282273f6000000013264aeb71a17455f128000000023b7f685d830a705c00800000004aa0bb0ca662d3778c600000000af91acc7d6796b0f91c000000016ec7d3ba166723c8448000000033e538950dcdf39d667000000006d3797931d765b78f1a00000001022596e938c19fd3dac0000000209fe2cb0488ddeed44800000004d183b6686525d5f98400000000aae29f653b76921a48300000001719d5eb33b12bd53fa00000000369199d5467cd48de440000000097eb5e8fe92c76112b5000000017032861cb4d7aea221600000003d000f25be0b4c15efac0000000b5c5a01c1e5b873effc40000000b952164dc3f36a6ff6f8000001097b17432a1f0c2ba7a000000021337099933e1a7fd53ba00000047dc1131cf2f124456a8c0000008f973db2f6a6e089fb76800000136772d21583ae004ec8000000029bc5221b90713501168000000053897547853c2f62d8538000000b382391bff048a0eadcb80000017b35ea311a59e706c02800000030ef051f260af2b36bfa60000006953bf94906179fe8d33000000017137008d7d2acbe14ff000000030311fe32b4b673dfe1b00000005f8bb416559bee31e4ba0000000ca1e6045fb7b2dabf0fc0000001a5f816254f10aef0c56000000037048ade5bb283489bb2000000074a1386fb1a1c2f326120000000e3649f0f5c6763dfa7c00000001e08bb2d4bbfb64da8d200000003ea336d1213d3070feb1000000084ed919f58e6896b9df0000000118a1ea93d08dadd6a40c0000002154cc86c8de147ea02900000004693c07cf4a0db9ab4c1000000094f62a7c791f74da29560000001345536fc5cbbe68ffd1c0000002650c7ee62e8070edafd0000000511065431bd6a303eed40000000aaf8cff6adcec83e2652000000161cf23b6acdbc20e8ba80000002aa63535c64a29d15b2a000000058d3c40d3fdd117c5c940000000b8e90b9bcb9482f37702000000186e79b90f32edaa82f5c00000032b46305b4c304cf68ae80000006dd2b2f5c43447e4f9c40000000e804c4fdb1d2cfd9e2720000001e8bcfd674aa2d0a750a40000003fff79e1a95bd99c88fa000000085f35b04314273985a8000000011acf5d86c4cb6fb51368000000252bb5e8390aefdadc26000000050da6269a21ee7a48d148000000b274dbe53ce18147db54000000186b34b9d2801e92d4e800000000aa432676d2a8b1d81c2c00000017aa51df6eac32eb672700000003293630556c45e0e60b0000000073a539b2b9a3a2751684000000106dc7317735d9d1e6bd8000000276eaadf95aae0953c4b800000062470ab5344c794f7376000000105ca6677b0c0768ab8980000002ef39e0ed34ec8447b878000000bb6f24314c2db34009e70000020caef136dba6e7e5a4a5800000419e0de31c52a36a714e02000008e460962c92f059356611c000011c4980582532303fb143c80000267c32bdd5575cd70021180000052ea0f42af6f255fbdc13000000a5f6473fe1a7dd7c17e8f8000016537819aa0ebf724b729f8000030c8cbff3c1d360f125eef00000692dd0eaf7ebb0403ef1a800000e29241585e7d876c7a327400001e5771a5f12a8aa2fb3eb3000003adf4e93a9fc41138b27bf000007e7e8c77daa47d011f7b2a000010e78ad190976a52c302de40000239176b485003a58b3d47780000468edfdddccacf2e96d14100000957d0958e5d33c9684f99e000013699081b763a9a3f02802c0000295f65f939839354d9ccb5800005700e40475303a0907664b00000b9bc01eef8b86646c33b96000018ada98d7ec84bd3cb766cc00002e9735d489ccfdf4aea73d8000063606b023a6abab841324300000d31be54db1a8f9312e34e600001b6b134525f16a20dec2a4c0000367a90955fa393275edf9d8000073f91aa8f10054e9b2d3eb00000f5f138e534a50d2c33da0600002025cb618af72aa92c188cc0000432cbe1f004f5b13db5a11800007aaca9758b7bbabeac37eb00000feab057f9dcb0f19833ee6000021800888d624bce127c310c0000472bd29d046f9c78dd69098000099ab1de7d5f671b7ada66b0000142f933ad146226604be0d600002ad1bb1d5cf8567d529220c00005cd8947ac816b9d5b4087980000c7abb4d45a6ada15a8478b00001a6ef9b1914bd80092949d6000037cfdba40c7aea413cc1acc00007a9e4d8fc6684793e2ab69800010e1aef0ad2167b0c1acfeb0000251317f17498c9334095e7600004dbc474e67dd9be57aa252c0000b42c7155052ec0d505e7998000192c12650cbf26211c5fc03000038f43f22e7dd0232c8baa26000082e01da8d8dc1d644c394ac0001338fad7c59bfc4e679442d80002e5c92f5beb5e8d32619bcb00007418f014a33f64406465da6000136bfa738a3559602c4d212c0003a780ce38553286ded1f27d8000ea82deb739f972602608dab00003fbc46daf1bd928f651b1a400008972ab245a1d403c5bbb4a0000126e3444aafb96ec233bf60000025a1eba2d474b144b14f8920000509d243ac720a0717fb7c460000a8ff5878aefe5d5a139fdac00016aa6b93e6c974fe88a9cf80000306758daded4f81ad3a8ca0000058b1622fcd87da111712bd00000be2e0db4efa9fff1dac28ec000195e357424604daaa56012f800035476ef7562be0b47691c4f000069b9cea3edc4f08649da47e0000cfcc84d5255ada7f38d698c0001bc43c30e27cc08d23116bd80003b1ada028c2f96e6ed9292f00007afecbf2e02b5ee5060a616000103ad3e08371a61ae5057aac000207a181295865b3a82c726b800044ffe525d7abbc181115f8f0000907ed6fdc5fc1dc3d5998a600012e4ea2a7752549b1dfc734c00025faa7d60fa64e6a2c0f05b8000508f0edea04d830e7b2be2f0000a87824d17eabe5eeee098ce0001600edf70d8c2f3f31d1b48c0002ec0a909fdf1fdbf50089d7800052edafbe1b5a323e6fa39430000b04e74d156926a451a50ba6000175773e1e1b2e0d6368bebfc0002feb89282cd54652918844b80006548d6594daaf86fb9e51930000d6cb1d4e0cf425a2eabdc050001da5ad12d755e135f9e3655c0003d3517f6d2f290ca3ce2bd1800084406f566b41bf608ad590f00011e5f9b2e49ead359f4e912e00027bd067d1e0a05f1f5bba59c000507b7f748d0572f5c61a7af8000b39c2028eaf9511632b7073000197ad0ffc4a0140626bde66600036ca9867ac041f1fc7f26cac000758918443c2dd15fe112a558001071d1e744683d9e98717e530002544caf12f3261fb20915e9e00055cc8ccdc1175e70f29a024c00012a14313957758762abf8bec00095bb6e5479f4f2d6ee5e7200001017c6a6274ed70de39a402200022913823a8ff46e212a3f86400048f5014f2437a4c1f089171800099d190bd072940fbcc180ac00013064e094ddff4021a4c402200028c02d818213712250ce7ec800055268455fbe25880c0f1bed8000b4a1a59b7975fb9bd47988b00016b4df9bc464b3389e1b6f1e00030acf8912b0a0936e47a754c00067d97f87369d8c4712da0bd8000da0efa2cf536e94918d9bf30001c97c688fb604c2921bc7c4600035b3a11452c69825c17b3b0c00072c42fc416467bc176f51958000f4365651dc0676898c7db0b00020005f552e2585810c6e53f60003f83e02fcf93901a9605eeac00086058a918017ac80d4bc3c980010fc277429e06d0a89a8721300024126f356908535c4d4394c60004b830f57791beb27e4fc71cc0009de62dcfd639a6de3b20cd9800141fa085aa2dcb7db9a36c5b0002aa9a7397af4718e5cc392b6000593156f57629e86cd92d990c000ba5442db4db6c701bc041f980018bb319476e0bda41b4fcb730002fb27af382c7ef3f50ebd3e60006533a14704015bc75a150494000d645796c387c6c3dba10b858001b7b119374a7f3f70474d68b00039bcb3a353333bb1eb5a38f60007e19c3d90dba91852ffa5a4c0010b039fcc2726774572180e480024c40a54d9037c1bb5ec417b0005045f310a65ca412a9f04c86000a2942fca970b1d949fb49cec0016acf134be53862962cd283180030afe64b115710546d96decb00068ecc59bd7e9bf73c8d8ea6a000ed55db34fa2093a85bec3b8c0021387e080e33b6797b99f1b18004b483c7d52e500971aa7c10b000acdcc5b858d6cf17dba772160006808a12e0cf2bb812fb62dac00101744874ca22e5e075506278002767d3c95b62adcb33efe72b00069b2aaec0a76fedabbd037d60013ed9b6dfc04ee558437663ac005018fc3ffa90a4995392eda980000024eceff120839b1872418000000ac114555d933d8a07eb1000000521522ae235b4e98f4a39000000cb08200949a626da45156000001e0b46b2e5c83333aaec7000000415468adfadafe14b30468000004a1a811b4869d65050090000000fb209b39c3936f7e4fe84000002f6e765125fda5e5a4c86c00000befb9fe94e7ae312500250000d626c750901ffbfd643336400002062d704b5f1365edb2a5fc00009918a0430391aebbc682910000566a8c1424f2e7ed10036a7000359d7f9329c1f164c77c5f500001aca5c2fdbaa146683b69c240003a4ca1e215ec457d3593c77800050d0bbc10d757e1c098617d00014ab179394061acbc21d42200005389866701c3972c63fa187800000025a441cb6a175b8ad94cb000000b03401a697ccbc7db5724000003e4b8c25fa8050ebb32d200000088e50de93b2c71a45498c0000011b87a3ce3bbba919ade44000002293288d79e086bbbea2480000036b01b37c59ad9f6843530000009becbcd8eb28a575648fa0000021009525595e7fd85ea8e80000061620283eadfb4d7d63af00000187fe1b02b5516aeeb57440000210f807fb15a5c8374d2c54c0009d20eb18d536fd51f9e91ec8002d8254edc6380cb0d5177cb80006f8265469faf06af969b19c0000e9c97382405d5d7ad21b7ee0001fb79b0dbc1c09fb859614180004009b49ada7485e3367415a00008ae128aaaca09ed1d81cfd100010e339b5d10e99393a9a62de00039a040334716de8f0df8d910000aecb6ae9c0a84c6c22df0328002b20fc777d3ac5686f98ca57000000132dc9d2d9d58dfea02bf0000005a2b5efbab32d02d7619c0000015efc4523856b0955be948000002fbd308944d68ec6eaf94000000622d95ecf77a7152d79be000000aff5beaba1be36bb12b14000001ccf1f8274aae6d13274f000000527d02b44f8b33576caa3000000cf6584f8ec1ece4064f080000021e76688f2845ac4ba791c0000066671974de952c1417dde8000019c0d2eb385e541ab8ee6f00000bacd31c458dfdd57be39fd00012f288905b29bd49ca56965000029445b0a9cd8641f7c06c36000055e24868627f690a5eb7e640000eae87d9add6bc0164c86b5800005dc0b3e5e7be460ecb1d24a00021dd200725c01bf85035ca6e00010de14fd5661c154073d956c00050949af7536e25f416a7d648002871f16dd2e55e313cb582650002a5194c5257797889c41d5e00005b8c5bc1ccbc37c40c5100c00028637b51b2f61c1acaf76e00000640658c671b424edb3f05ca0000ec605227827a9b38a1b3a240000b57061dc47e1ea7ccf3c9bc0001dc6ab9581fd0a3f536267280005a4a782462746b8114d574300016ceff6183ddcce77bbb18120000000a1681d4f3348200132ed0000001a2b4638075ad2d3adc9e0000003c499bfaa4219f964f410000000c57f1c803123cddbab740000001b17d9beb55f88bfe422400000036b180610078245b71bdc00000077c202940eb9e1b856b74000000f1ee57802c7efcb0f5530000002104bea0054592837348500000041ee59643cb13f56a4e000000009beeacc4b1813f1575f64000001ca6cbaf1886146d8c96000000051db77d68f5b92894fe1a00000114fd838f76ba48add72ae00000018ddfb4eb1fa85d4f3a2d0000007e719d699f2ab019ee69800000182a5f21622c1c165406a0000001e7e7c218af714ad64dd0000000b0b534c4fe29c2450877c0000018361fbc4d6d84873f3150000002eeb66bc8c3ddb8a1491b0000006f3d6df4116a189e455e0000000d25132f8cead61f833568000001ce2a31e5ddae8583b4f38000003f7d83d2070305e1825d100000095b9fb466c5f2bf9b21d8000000b676c5e7d7bc0be92804c00000372da323bd2ece0dda1f58000009d8d0f55d918c5bc031010000018d84000d8e7577c1b88ea000004116b9923be7708d210fd4000006a9d12f8204f423ffce6a800001adaf18bc1d4025b86917500001e62e872576fbd2b085edac00005d7553423311ede88aadb480001578dc57eaa7a56a09988910000331aee1c14a35c72e683dc40000775149529ed419505788b880000f0e83722c144f96ed57693000005b30e7abaa2ad18e6848a300003d525a05342554a9ec85e99000035c7771780faba302d6b03c0002cc730ce1f665d24820a31f0000164af52bd79b55b2260d89580002d923ee0f57c90b26f960170000640e27b993f7a9806114f8400032e41ace9ce59002931009f800076e36490e6efdcb819b639b0000f8d414e4e2a1e006f47058100008e29c9a6549046729f3fbe600016dcd72aced7e2258aaa66000003e7f0973261db56887ccf2f8000bff25a390aaf6d5c0b0e27e0001f7da25e03eebd76f2c9422e0005f86fa24c65119c396623f6400182048d0a00249240618df85000000001983f0ab5a0d36cc1c70000000032641f60e14451c8ca6000000006d0a35271e6bdc0755c00000000e5c4b6da1ada3fdd03000000001de60d5fcd4e29b97d4000000003a6317e1acb8ad69afa000000007a4503833289784966000000001025242b6c68c5f08018000000009324dff9bb755557f90000000040d3d5ccabd2e8522540000000086e38174a04f11457580000000048f9f6167d9549b0a60000000009d682818d1aaa15669000000001490c1a508fd91536d8000000002b6dea1bb2f467abd6c000000005b4d89296e622cd26e000000000b9a12e6e4ebd32521d00000000183efb20f21910021b000000000331c77547ddd0f69254000000005f03946262fc4e0426800000000c7bdb1990d467acff70000000019604b739b668cf2b2000000000350914da52070da8da4000000006fc85ecc098ed10abd800000000dfdeeefa860ffb33e9000000001d6870ed88b258845e0000000003f0dcf110c47458ef240000000083c22fbf6711fbd0d780000000113cbba5adaff2968f50000000024035cde7e6b1fb668c0000000052a1f96ad45c2fad7d400000000ace6c572e2631353b8800000001876f9026d9ce8f69a30000000036416f298f9bc3efd2800000000804015cd63a5472e29c0000000105fbbba85695813e8a0000000026b14bcde7f8fd080e2000000005ddb25124671cc9908000000000ddb1402d00b4d3ab5d8000000026d2e97e85fdee507da00000000814855d973b802f91ec00000011cef6512173b8fc775c20000002672e0a139a57cbaaf6ac0000004fe6cff2a1378f82c5ff8000000a94a1cb1fa1b0d6b5f0800000016671b18611fd03f70ac20000003071d8404c0aa57b4354c0000005e051e85ffe8afa99d688000000c6f161c0f09b002c8f01000000018ee6f8a63bcc027f336000000034c1680b1dd30fefa4680000000673aa551df0de1923a980000000e0933955e3128afc98800000001dadf9a971fc202d22e600000003dede0422577c1fea218000000076e71b3c1cff641f9ed80000000fb50027c10815aa27fc000000020c4aa7f82b5816ea556000000043236dd9085c5a8f81e800000008e34b0f25a38e81b3f90000000121e5be5d16ecbde7fbd0000000263f8d533287f804c96c00000004fb932ed35947bdb63b80000000a4f4a8e59845c1d5a688000000159d0c97158cfa27e89600000002976b2509dbb959fe9180000000566571ed5b9f418e2c540000000b2bd43caee5ea9598578000000176a0a232c325f09909300000002fdd9c13f6d87d4d6d6e00000006534a156eadafa15a6580000000d5562e79056816b381400000001b949647bdfac144cb81000000039c3f35aed67ced206ea00000007447ac58945c19870c080000000f07d2df17238660a53d00000001f78538ad02cce5f698f000000040b11aa9c8670d3809fe000000088a1f8a980a766d178c0000000121430344541a5e2bb77000000029222f7129c10c82d261000000055978b1901368da857dc0000000c28e5fa09f8c349477a800000018d5749f5d2d0cdb32a580000003afa0c142875bac8051e000000019332e4a0c8da414c57a00000003724d3c417c12e3d322c00000008262b6c244880d28b2080000001377fa359283ecf9f6f600000003977b7a841c6104437280000000958ccdb1a42766e742440000001c14ff916aa0db704ba70000000707078236900bf4264710000001068c874c2f33b2586814000002fd2937e566b8bc5a159440000067ecace0eb91238278436000000e0a1a4e331799dfabf32e000001d31688d4bfe9ce445342e000003de80f437b630d5e701794000007ab4794863276ee1e4dab000001066305af112dd33819e540000023816e48107c4fcba838160000044e02e2c35a8f92a055df40000091de13a59c437a20aa88e00000131aeaac452b502874c4df0000028c452323933ecdd3fd2ea0000057f83c591caf2ee61fb08400000a1d7a330db5d5d5e1e0108000015be0b75ad9240287d4c96000002c861d959f9fe56d253dde000005ed16eb506c0581977374c00000cc1b4a3bd81ac6e955777000001b54712291e7e8cbcceecd0000032efa334a971d45495c6fe000006d88435035cf0c04d5000400000ea636033232b92b1dd251000001df09d1ed03b98a552a224000003f7fe4750c96e883dedf100000081f63f5fb7d70e6f5d59f40000116504e1aa221193169557800002513fb7fd5f6c358c906e4000004dd1d456c818fdebf548b800000a1e4ba4f129220fb97a01c0000155d7c9cb791f0d96f3be2000002644c9d5bf1e7d4bc2e072000005174feba11c7cde5edbf9400000aaca6622a0204289640aac0000163157fb98381a2e9fb4da800002ed1b28aa7b8f6c408a4f90000063b8eb85f9a7d389085e1c00000cc6aa8022bd3c8e14e431000001b1a3feebcd42ec4dfaa030000038b0e85895ea6e715e1772000007678c6f09789ef53da281600000fbba8200bc30ffd357105000001f2cc96791db5b4dc71cab80000411c524a6215a3a78e0795000008a3de580466985eeefd11c000011cdb7bc7a8a41c6354bb38000026a2d93760f122ecb0bf720000054e170da10f53a42a3b09b00000b6ba40a20a302db3ede5ec0000180c46428dfba831ba50d8000003693659d95ca9812ba8b8880000760c770eb92351b34181a1000010b50e05d592e0e980ec4760000255eeb6a8a23c82e0f851e8000052316389746e9942e0a37c00000c3f37c7174b845ccd3ae3500002306965101001a4774691800000580d458936b21cc5ca6f6d80000e677c8bf13fb82ce03172900002b8de0c9b3e196a4c2fceb20000af7efef6a6d3290633ec780000022be16814af05220821167c00004c5603bcee6f3eff10a30980000a585a4df12496f145f423600001650decf0a891aac29f832000003867ed9891841f822b3d2e4000078260052ba4a23827e51b98000102cebff6ea26e86ddb6c94000022aaec87707f74d2545db2800004b4fc065c93fa59433656e400008f0bf43dc494ecca3c53f200001321c161311722d993629c80000271d4b06f26fbba1a76a746000052efb4cc0c5b50dce211d340000b1b5d9d59207fa2d7999a2800016b7b153ab9db36d220168a0000306fda2e21561e73b76349e000065a8beda53ceba73be2c8780000d37b866e5feaa6db74ab3e00001be90d4566d57f3a10b129400003534809ee64083b187e0bb600006f8e40d31e3d835fc83a19c0000e7ed6459451bd45a5f49b800001e94ec5c85f648fbc6a667b0000412484c61ec2991a9002d9600008d9f5fe20a5bf4e2ce5e0200001283637092a5fb194635ca9000026b1c8ee599b3204423f0ff00005239c882a9012a80509d9a60000ae1b9a43f15fc9a1ba91a7800015168fbce50b3c21724f2c580002cc76e5bb856e0ca9ef18e200005ec14874a712867d73154600000be66e39cc989fcecad6501000019a7120fc0db80bb1fc39320000371ce7a79a5c15884d2819c000076a5b4d0644ec99e0242044000101b47f71155e901df1517e000024a5975b99505d46e3f1b560000e9791fd2b4ff721d73eaff800000bf43555ba6ef075679822600008a74cb0c1692a494489f78800013055c6d8a308ec82764e4b000029405d89e449f8e8f624f30000058fd483a0a56148987df5c200002da8253a636d835e740817c000062c6896322c436d937fea580000d499905efc2e3243e8d1e600001c1617342eebce3a568db1600003ac754774a9e02013b6ced80001c24a1d1ae0c27ecafc87da80003bf30bf630eb6f7aff479ea00008124c60c81980a433387c14000114d4c02797e25028464ec3400025934ceb8d8de1f91831237800042551381f2464707439226500008eab92c7947ea4d6789cffa0001315c0265b940d4543dfaa2000027037ede58d7852e566cd91000052bc2d6618e9662a9576d870000b14a209ea0353653c2c651200016aba1c867922ad3790cd73c0003056a9411ed58defe32b37d00006576b2635f79f1f3666b9080000d316b388e8055bf5d842fb20001bdccef3902dd25cb9fe507000035196c87b6ca694dff2a21b80006f58c964194f5e9cd7a065e0000e7799007481fb64d1cc1cd20001e86eb3ac88605d874f2220c00041080b6c7e2cdce25f4155480008555934fdc3470ea198087f00011ae351b9e323e71c397fe8400026a534fb612c3163a438f5e40005221030cf7db2e45f0b37a98000adeacfdf542aa1bad9db43800014350e2aa1ffe37abe1555a00002d20c08089e5015c2600db0c0005f7d7b58e05b27c0dd97e518000c0572e7cc78e8e2ee7c1c3e00019e92579e188fdba2f3f15e40003660dab7125defa673156db00007514e4030c31e084362366f8001034462c98007aa39f09f83900024de2c94d506b90a550fae6200013daf39173fa29861876cba40002d1295e01bf501e7eb9da6b000065b8fad02fd21ac8764abc20000e66cbb55b4518fe2b73dcb800020fb94d3342fd534c4db35bc0004e7c7791c054fa3f6cb9d5f8003937fb522490bdb7de57df8e000287499bd067f1383a507fa8a000774fb7460213ba856dbe128c001e1b357b6c89714980ac0d4a80000147bc63a20a8cee9d60bd8000002ca07a91fc8633e683fb7000000432ac7010bac6b55609eb80000198b9f5d22ef9c62ae011d8000002c6bb7d56eb030a4630a4c00000c9768194edc98a2a329908000043c59fd79bd9a574b2a69600000ff5c7cff2f5c5caebb554c000014ad80e2d6f237c93a5ef6800001f77523935ef2d6828e44900000a1a7ec7f2d983f4be4fa1a000028b2a16f10f3083e4016b2c000219f5f242943328ea380ea8e000990d7d69d3c5eb9392e074f800501655c82a795b629fdc7c87000c26fc75862e7235054a004900018717f81dcc1102f19ec994480017d70beeb8ea3e0b042a0b3d8007af79c1e20f832987e7c97c2001f003d0736e8053f4c63fb408000008ca784bf8bf5a0737f7f9800001a02c678c5c6291fbd124b0000002c1b5ecc0b411ca9ece2f000000ec9deb2343393324e0d3e000002dca4ca9637b252949b384000021de4449ecbdefb60997cb0000010dcdf41dcf69110a9a1df000003455d6f3e3c0449cdfd27600000da894e777e14430d1c2f980000365d17a980380bcdd7cba300000db2bde1cf5a93e89e72b560001158e4b9d6b987240c2096ec0004fa4f03d6ee3b2130e1cbb04002048aad566adff539e186449000846b95b7fc83a8d32b84041200208ea5b3457dbfce29416354c0000072864003381080fc1a94e8000011200f1e572a5f970585d100000045190039fda4651876c770000017937dd3851c39ad69f186000006cb1b270230746dd2201ec00001273c832ecae3d6b68fa71000003a9265be5e9a5ec84d8a4a00000e8d3f2821e2b02f8496f0400003ab8747c779314a3729a65800019f1b100a6533d723f9f4da00008f0bbcfc63dadce6d8c91a2000296ad8a8a8d3f616e8543c12000b27a654153845d6a7efa84280022c77b07fc11422eacfc1b1d0008e752f32775dbc2a9b242b5a0023105f5cd4d411fb9a40e625400000320385335f8a48d5c17788000006e6378ff0c369ad024839000000f4652c1b41189b8f9cbaa0000021ee41a7ba0570228b2bc4000005865535dc2b549942dc368000010cc10b743536159a02655000000464101ae433b07c51a489000001841d555d1aee105064dba00000626e2b41a0e7ba40838ea8000011cadc2c08885ac58abb15000002b040b2eee9c41805cec0a000006b4f3682a0fbe522c883d400000fa8ac9cede82c6e8a13d8800004005f1f4509d5f98977ea100001029e6fe30ffe21da2e1f920000698a881069961845513cc5800024d415109513840e432cc8f8000ac198a3d29d5114e409c12580020c1fadfd537a0393530a05600051c360cb9c78506afa08e0440012ac4f9eab865dce9b847c0e8004cad9e06a47a958b4edeabdb0012e55bf8b678bbace5fc156f60000007828d189cc239dfc09ea4000000b95acf9cb7ab10bb15044000003f6c60bf6157b012890290000009808c7104b302fcf4637e0000014c1f5d8e2f1d2999c52340000029e04103142e48dc5f1308000005ca307b65338e0bde6b77000000bb314b8ec31eca14b887e0000018d0e043973cea06d97e3c0000038cb509b5805a3c57fc1f8000008429e5d43fae19476056b00000125de8732afe7d4af1f9f6000002915a99ed87f5e7399c46c00000636f02debd69dcdbdbf0780000127b9f5e875a480853c8470000043240e7daa33556674d29e000010c2799e96bb3bc46ced08c000043b6bb22d1c4b51073ee6780001aee27705c158eafa5d4ad9000052cf42367e34a2337b22fba00015fa01242f595eb18ba834fc0002cc2a3a7e2bd450512d60dd800061ef30be6cf4f70f3dc36470000c58a201bec9ec4de44f056e0001b57d1debf4eeabed3c33d440003747bea94fbf8317d4d16a580006e8c5465a3b30de4e61823100014ea583efc0f9b7a298201c200006b4e4c1e39df3ac1a3fc548000b16c46f498102213e85b700800169417ae6caca12f79e4784d000316c7f53a7f02debfc3c1a2a00064dcd58809dfd260b91cf254000dcafaf35387cb9ced17d56a8001c303d97fa6783bac8a63d6d0000e7593d1bcd6fc9ee2563b8200020d8edc929e184fb661918ec0004b9a1544aaf1b78e83027198000ad6bdfada2b7c209c06cf33000185acfdcecac8da196d24fb600039e7d5f8d5eafd6e9fe03be4000adb7f17383775feb7b2276680027cd3a5164e6c51ccdd55e71000a006ea1fdc731d16f194007e00288e45849fe08c987a61e35cc0000008fb332f80786c2186579800000142af083f3b881a39c61b0000002f15259ae423515b0d6070000005fba6ce76215e5f74cc26000000cd3261a82fd93d1033924000001bd69c09438fbcb3293b48000003d8f4e5a9603a3b2678a3000000827a10ad12200abe9628a0000010dc3df0973ea7c7732f8400000247ab520fe2c5076dbf3480000044afc55d1dbac248298b3000000964b0f7745454a87759fe00000144b7acef78208f4b55b80000002ba18c51dd212481b6934800000595e120c7e9d1c2ca579d000000bcbad6e78f789d3e0bf9e0000018aada3205884eb1c479640000034768741129e950e1e0ef00000070c6cf8784a4d1fd3045f000000d450a812cc5720a1c68ce000001bb7d94e3a61bfb4aa8f54000003adbd91bd5b37ab8142f28000007e51c66945bf3f78fb6a10000010dd99b8b89403a791f08a0000022bea829f159718fdd78080000049075938b0190386725d8800000994ce190dfcbc53fe933d00000147b51ca66e11b7b41c3a60000029a655b1b6807c9cbe0b0c00000575eb2ec0394fff9ffc7a800000b70ea054ebc6a161d05b30000018638d6467af9fba30a182000003449e4b80175c6b946e78c000006f4c5e246705cf3ce09fc800000ec03f9734779c38984ff1000001dd71e3da9045ec898274e000003ecf4c6670562d4586e434000008d3f7735bd1ac22d154af800001188d69f9a11e80c00c7870000026703030c3bb546effac1a000004f40f263a59518b3a8c0dc00000aac4fdc661d9e082f72378000016e6ef16fdd79078b57a870000031c71cfb55450a97f63f16000006f3ebbefa38c20f2bb898400000fcde23714e83096ffe90e80000224ee314b1db965fb576e7000004e9096d1b4e9eff2d4540e00000bb78f6d7fb1519a8dd532c000029708f45f9ef7aaccc959d80000a95ca456305f15a3d54bfb00002ac23976afa00f563f9393e00008940a929bf04a849f32fd380001d32467b6d03caa984ff75100002e845023a59fd538b5c4cc900006e8f8f0017be6e5a4e3ef9e0000ed557a10e239dbe787c17a4000203f70c679c796be9006747000047595aa4ae8c1fd2790b71400009763522c474f205547c6f72000139599ee02e16d3cd91a84380002a6db6e7daccd17d54ef74c80004fd05c30df372de4a4be38d0000a3a0aeca9707a26a306f79800015dcaa3ace8436d4f20b79800002f4d21af93b9e08e055400f000065cffc39e9878ecb06773f00000bb915487611d82144a884ea000190727cd5ff4c1ddce0b8ffc000360a80d800079c3eff47bbf0000741a70020053f395ae287470000f536ba06f7c061f2829ecd20001eb142fcf8e67d696623d06c000402c93acd6434c4fe9b74ee0000886c65ec8ee91edce61f069000125349dba809ab0e7afbf24c00027333550b09d4f7d3b019cec00061bf5322b54218cf452e9bc8000d037d46e89a933e2639ea3b0001b154b14f25258ee76aa6f86000392ddc9100656893dfccad3c0004354e047a3e9580bbca861d0000e5862f2fc094bc4a7ad0d7a00016d34a501cb0d65067a414580000da2420581450ba7bed77c700006ca3e60102ce37197972ef80000e93aa550ab30b125f4095270001fb1833c5fa2cde8bf55792e000448b6bd477c3b9e3b8de87040008c478d246918ea67e135791000129b731aeade108f52a44bc70002681436f7992cb2423c39a8200053727e6430aa599623bd3960000a66eea361ef8a10a176e583800158137d6b035d9ca8a5c15ce0002e8ae6fcdf240a3dfbcf54ac00064394ce24a3ae33c325cfbb8000cd6a33ffc66e11feedc4d908001b25d9374f3b4d9f0eeeb15200038cf6088dd52601470c6d110000790091c38f73f4920358dac40010489b1234457b5f3775afc88001f9eae84ef6ab24ad1790522000433e1de1b1498516252088de000908bd8697ca518ed4ebe2eec001354155d177f3955e29df7a90000a51ac263893fef2d15851f500015b02b1ab7b00c2d38ebfa640002e6f33994eaed2de0f129b5400187f09ea9ebe3b379a063aac800342d0edfa7cef6012dc2af060006c96a7f278eea787a01c8fb2000e54ae8411af9dc2bbea75d2c0007bf745e1f6328c9d2a456a3800108097d9f9986682e822d79f0002303aa765e7a32d8eaeeab8200042409280bb33352ae5a58c0400094788bf3855917813f27eca80013aa855257c56d2a8b082c2900029acd2cafcddc47054fa7d160005da521f3f156e52adf676d74000b8bc47ea1dba2981fe30a4680019bbbbcd0b880b21747fed9900035810e24d52f9c715c039ad6000745f75f0caf55938dd9917e40010447063e6a3d043a6eb9e218002502aef9757a200aff7d204500050ecb9605e296cccae203fa6000b971eaf1b294c0cde3868334001bad60661ca5afe1f05ac6f080062d6427a6df7ec84a66706eb00196d3b5cc24a560abb1510b2e006719ee903e62e6f952e6fcd4400000136e1ef321b9ad76ab9b980000029bdbbfa01edb0571a68100000054f997b677e7ba17a7ee2000000b6832b94bdef730e5cf8c0000018d044d9b61e9645149d180000035aeaedd841e49fd89e6b0000000ef32b56d7dbf25780e260000000b8ff4cf0f48c20d9a918000000182d02aab47e43acd3c9800000034b0a1fcc66eec6a2498000000069677cc9024677278f720000000df1b43a01555dee7fd580000001d1f2b9489281edf2d4080000003af5e31119de7c56f31c00000008052c0fa7ea5abe75c900000001100e33bdc263720ab89400000023ed4e7cf39549f4057080000004aedaf7d6b5cd00e427e0000000984fc8d4290016f73d0600000013d9a12673a3a6fa307b8000000295d75cfd1c5ab3cada00000000548a73ff4e7d69b54d750000000b2ecc8335b7d4d28c1540000001797cdf31492e512742f80000002f85290ab7844b1dee6a800000064855cd35ab00c963ff80000000d3fa96531746678dfff40000001ba6162ebd25199ae07540000003bb3e53f5a9c4bab3f2500000007b2c301acb9073c208400000000316691ee29d25240df6400000006a49cad48cba1e9ef504000000488c2d893d172695ca6600000009c7519ed62bb6e3e6253000000139ef85e408a0d6264b7a0000002d1016d2d87439ad042e4000000140a04f32ca23f72d974000000028460edd56cf3ab84d6000000005c0d938b0b6ae3d0d1660000000d9bf95355853be30703c0000001ca845c16a6524a650ef8000000445e0d16a103a72d5b290000000a19911f2c93d2ac9fe780000001e9def4eb9bd01b946ffc0000007b9b23da1e71870b57650000001f0768afa976126a564310000005928c638c47fb4e2a257400000096d7959c56afe1c887f0c0000012ea70244b45cf99d865a80000436a21e56626f70a4877bd000008fa512280209b64e5342d80000129f42fbe739d3d2fa4f754000025eb9b04148bfaf5e9aa048000051893947648492f32cabc300000b199a9cb4c3fa84e81ecde0000180b6e153ffaa3dd8fe903c00002f8b0ee1d318ac5e2a464200000676b171950b443754a2f1d00000dfc3fa69f4f9a9b47d9ac200001db187aaa050093d35b0b4c00003b6d3c0ec10f751837cc0f8000072d2af3e884944f5f6fe3100000f5f0395edef495ca445e5c00002154c9480ec9b80cf9ea3cc000047e6c0d700338c4f232396800009850d67b4713d5c217f5cd000013599c615a0746ed7b189f60000288e1c42032485d78b6956c000056857ce155538dafb898b980000babd8772c0c330fe51b626000019102504940eda4f885b8640000325b6b37d08d00f57107e3400006c064778a492c138dc35a800000e1e2303f71fc446da8644100001d0689c8ad77f8142f9fc5c00003da4cdc9e1e353a5d49da180000844c204e3ef705276c5cbd800011a9a8b2d11d1f7a157b62b000023a20ca829cd4e3261b6cf200004c4cd201d09441b4191da640000a2a89c0a66578972e4018d8000156388d183a448011a00b7500002d826150fcd04ebf29897c6000062c906acb9f8548fbf7a29c0000cee51c49c0d2445c063c2280001b73fa18422ac95fc2a1f9d00003b6b072df5e89f64998391600007c303182df2007649c2bc5400010c67b843f1bf3b3c91e89e8000240059e3e892aa3f7fb8f6700004e791d9cb1919d3d024842a0000affc0bd36008e9fdd9d84ac00017afc4b7ceda3c56aec388b800034f08216212303db80c4301000074be982d5cee38ca1033e160001089f57d8b648872c1ff835c00024f4fb8b474418d91553644800059215061e6b8cf8e112fab50000d47e1838242e2eb5c43419e00028e752ebd5813d24f260aa9400001869dc51bf5ef3ef46febb8000062a0de47b53d559e9c03e9000053172456780e35d252ff2740000e7f65bf4411a54c4461505800016a3d472ab7d98d198feb5780002c916c76276cc5da966f52f000060cf928e3c25fb7993c4fd60000ce2608b929b34ac47912b3c0001ab600870bdac7a2de8738700003013daf8c0abb501fb7e59400006cbe3a772e515c41bc0cd6c0000e98a90b3fd73c3b009516040001fc546d50ffff2cb5c5e6490000411b064822368ca55984f2900008ce8d619bd48bba2518f1cc00012b448f5904bc3961d711fb000026bbfb6ecef971282cb88778000540353bf706368e66d4bc5300009e2a7cfa02d00337297813400014f7d6699ab35e1a223988900002b632937cc672fd26573bfd80005dfa494064873212f6c60cf0000ca87647ff663535c3dc530800019ac3be88b877551dfa2c2300003654295b084ba22427cb570800071c8bb0bd9deb81c3853acf0000f289c14456bcc87671cb11a00020ad9f4708b2210b38b1959c0004491f45ebfa8c00af398962000092f9bc5c20981fab99c018400013329f4ff016cc95068f4bb400028c39dc56b40285998e903580004c7cd7b3178c6a20f71e7c78000a3b0254d7c31a4808f502de000155c0c9ec2fc515787b79b940002d4947f56dfc91e47218836c0005b26c6e4e0a4c1ae86d30bb0000c337a6ffb8acc3e0ff3066f0001a03d9da3322247b2986e372000359134c295e7ab11c6840ad00007235f3cefcd5755e64f97818000f13622db40e9c5ee140be490002025ac3a6c14771d8148451600368d928d3b128c92f37714d5c0003bcf5e07db0df09fa8032e30000cddaa2252ffa8ea4893839a000231829cd74ce098e7a074d540002d91b72b4a3b1b5e93f5fbac000553b7eaf2947a95437b3f330000c1261cf204526d07ed8dd7f00019f5fb9d603a0014c3af586a00038920b38389b43327c2e481c00073e46db95ad6fac9aae6b9f0000fb2288b13643406a825d8bf00020390067a7ed7b77c2a7e24e000451cdecdce0a81c1b00359ec0008259027a7023747d530b45d80011a257931d83c8fb7413c2660002571339315ce2962b8a7204c0004d81d96dfe78a8de3fcfb820000a82316d2e40349df347f43d00016f46473c5953a208afd564300030a474a27c77220b4ef7de5800065f2c9ec86d4d4809235e8c8000d9a16726c7550cabd628fab8001d5f038d71ebd10dbd4fc29800038d5d585b99ed36b713a153e0007aa61aadb9a1a1a4c28fc0c80010756c7dc9381392c3fa97ae800206462146e72bd1cb59ffa0600045c3745a487c80b0a9eb5574000958459ffa474062c1f09881800138786a059340a59cd5f813200027a86befadc0f28e5360383200052d396012307e79c3b65e19e000afae96b1455b0a69bd92e0500017099f43f0be02e23f58bfa10003155f2369d67ace9daf8e603000692fbcd816a5000977987224000dcc4bd667746cc7c97bfb8bc001ce6336df5208ee839cf78ff8003c8e8a23ae592a76c3b3e71900081229fd58c36c2481e521b5a0004169bf96aa3d0528edbdc64400092be739be80bb26a5fbaca8800137748a4cbd38957ecdab7bb0002a1609eff6cd8b7cdf69d1de000596b664172b599a4f026fab4000bcccb54ce978e6a8e4d86f88001a51bb74ccf21c69299427070003a12d3fc8fdc1d7a7c0903560007f04621f0ba8044549d3713c0011933bc96120b4ad37de773180027424dffb0ba43580802da5d00059334b73dc86ee036a39c0fa000c875585fd9c68aa255f94574001cabb4049241f639e464df6b800445c033af835f441b65829eb000d3d01fd196c5d7c5c21f97f600db458a35d6b263a39a427c8e400ddfa30dd78cf1965af2fe9a28000022416947d3eb7709f8f910000009406237388db01bc6c5e1800001cc855016000194fb1944600000de456afe6468d69e4958d60001548b5e7a01a908dc26597120005c1047e190b21e70ce63025800193ab762e7c76469d77362c7000c346926028532fdbf173a35e0000004fd5282881755a5c54b2c000001da35d76dfb44806b50270000002a1f04b7d4e4bfbfb3ad6000000cb79eb2a9308861129f28800003609858f895c60ab6e410a000014b0c44c47067f8b4c40c4800007b428ddb933672f5fd0b5d4000498214d39399b97066b4b38000164a021d8169def3b03687df8005ea8d882d26fed86324bf870002464acc00f9eb725fc82039c600d38f6dfb56f5192dcbe8511a8000030fcdd01522bbf228e1b900000108936c06f5d5804bde845c000003d0d1bd80836e6479ca750000012c4b7a84c6444e4cd1b360000052173fe95b062997a19a9c000017a9c2358bbe4c1e612f9b000004329dbe5d12ba7ffa17298800010516a94cb340768b00dcb4000031ec1826b5d7ec06f9bc6de00012efa16f8e587c3b777df7e80005d7b269ff58534ffd02ec22000198daece79d556e00f065452000764a28c556b37cd5735ccdf0001da76ade73cdbec094c4c967400766fd561a848ae5169c4142f8000001d3b1e70ee44f190a8231000000b28243662419fe63c22800000037ce11873ad453ad78317400000c9990bd8eb8a6d498d24b8000028f1c59bfddc33c0bdd1770000091d5d6b9420a76a07b8b5e000023cd6633e9d7b5c1c610d1c00008f449d09a881a9669963bb8000194fb3c06498d8cdf3125ce00009bf5f34d102a3bcd3005258000310e78890c998f4ac63f8553000b1308f2990987daaf967799c00241e5733fd333014d8a8269280080fc60d1784527ec85ef2488801fbd13c4c77c65859e568c3fd007f24bfb968b4b9de69ff297f00000056c164fa1a842f46fbd440000013a4af96786fff581ca8fc000003091370c478f872f73da40000006e44297fc5ab4dcd2aca800000141acf2ca29716222d83d000000578e8c3c85834a6536f4a0000000a66f81ee06ba048d34992000004099e2404f4417833213b0000016c949c68365ecdaab1070000003e5087493dd331c8aaed0000000fb1b1477a92af4e833eac000003435f568020b812bd65d68000013bf335d5489742eddadd5000003352b6dadc8b7730d28d05a000140ddb63b5b212b7d483517800071c38eed60534a959b60208000136dc9d4de19845721ada1c00004ea8ee0994cacf794ef098d8001735f5685c91b75b403a4d170008cdf63803377c936654b929400000021fe587294f439de4f4200000003c109498520bd0249f6e8000001f2929f05915a08d6e524000000468d8c896d627f4c0a1ba0000008aca74099e4e36047c15200000223f06c8a84de29c6f4b9c00000751b66f94989cfa1587c9800001cacc3175a17f6be42bef100000732a2430b0b7826f92751e00002be3b663f8d0d2758f2450c000075ddcfec182527602a8878000014b5c1660eed84ebd5dea4000004f3ccb1f6020004de52ee000000f5c268c5e264cedba19a06000022caf901fef5fd67c370f2c00004619ffaf7f484edbc5ba6180000f231ec50e4b42145936004400033e86c2b01464caaf8d771da000cc16a452f8d17d5be95c816c003376491c66f4a5519cbdb3894013ae0cd4bca8739f220c0fdb9800000269be743e83342cf2488800000061846459490853dde90b0000000e681ffc9573e5c9d8fae000000262f65a163d3a775aad0a0000004f9b1e51ae24fc54e641e000000bdf122b4b1fcff17c2e2e000002067db610c3395a03308a800000503e2be6abf2f584d7183800000b8acc1a4fe4b4b6ee2707000001b260896bbe42864bb81be000003ebc5f7935363ec64583f8000009d5c7c9a47bf5c7d52c910000018813c141bccbdc2aa52cb00000386b6340ee2b673cd1129e00000e602d7321292229c786d78000007ea895210e1ce7b8fbb8300000249d922563cc35fce77bc600000df94a9c0f1099ce336c0fc0000a857129e0d95a30fa809ae000018e6df4e5c94549232137cc000070d9ded3fc48a0aaac1824200011448dced52a944066b53fb400026a8f5b9a35b09d0f57de1f8000c66d2f9b13329d0dba114770010f34b854104bbbc026a46e1600004297361db3138b6e42790b00002a2c3446274dfafeffe47c2000063d0af17ad522d3d54102520000421eee4ac4fdee90c7d8038000089f890c0a17b33ddcd5f2bc000149ba39f7ac06a29ee6b9158000e22d90a795541f1a03d947e800229bcea534d538155438a49f0004e16f52c0d65145f6b065a4c0002f145c5c05c3b04647d1a4680006d1873c9d0a5e5314179be900010cd789eb76599cada4ef07e000be719a811347070cd922f374000c930940182a1364f80b9e85800383f367fad48f3ecf3d5d5110044091fd9458e7f94bdb1cdf0d006882873c9843801a066f72aac00000098d2c49efe75003ad1b000000016912b501943ea069a616000000414956405e49d482e65f0000000b58963d03b897d285bc6000000140fd6a5c5b52b343ae0a000000338a6504726f55264662000000088a1b6bf212a3982bf87200000131c7d09c01ae22a479954000002d12ed5fdab44a4c273950000006c161e202dfaaf4d9deec000000fdce0959c3f9e75ec87d20000026a276847b58187f3413e0000009191b69d3767f3f18c97d0000004241a797ccc61375cb676000000ea29ed47c1eadb466492c000003add97fd9e1b591bef392800000f228e23440303ee6e8445000003abd3e8009f021fb1a6a7a000037994081154c261bc51cf7000009d80287abcede4da76aa0e00001662cccecd5096470e7bbf100003b8380ffc57672755c0bda60000b58d10714410661f8d1d20c001bfad603e7f189cc994bf6658000083ac7f5fd30785169b1df4000013778f775d43e8e6207f7780000deba1f33d43e72f901ecb5000027706424c08b7c2fca8e3b8000011630422d8da023e29c2e410000b3629ad71b4877c216dc1b80001b568055994ec03e692b6d4e000108cd4693edcff397ed3a6c800028183b68893ec5f31327b8b00016f61b757a3db35ecb83383e0000dcddd3f89bbe978254b361400021c20fa7cd949ef590a183580005026a087622010dde3c33190000c31f4e3122c9ae7e46e63360001e380d6e1f4c94feaa8e05240006b33d05b3091b32db6a999f8001b400318c80ee7685e4c3ba9001c148ad2f8be7b880c22ba568001e99486cec8ec18410ff7153c007ca2a7b4996cf0ca0a8804c380000009eb941bf57941ac0b9e600000017802c347cebbab6100d200000037a99effe8c85c8ea5cf80000009ef5f57922c4b3a8613d8000001ff7aab9819763c13137200000020a0cf0fead370392260900000047313096985a378fac16e000000981bc448e6df60ad869f8000001412ecfedff57a983ec8ac000002b51b069de136d1a59fea0000005ebee59d90e249b96f529000000c851328a768a230677a44000001b5b9cded9a2b878ab090c000003a3e038b06653700569258000007f16b96bc2a6b7ce4149a00000101c2996b94c9bbb11edb400000232290ca3d6f101d0fccdc000004c35906b6abf5a9a53abe8000009a199b12a76d63db5f9390000014dfdebac13779dc914114000002c61a747cca4e92472952c00000587769708eea2a59470f9000000af2fc120d5feebe24cefe00000177b903c213cab47e7caa600000330450e0b626eaa777e7d400000681e3483bbe92a3f002ab800000ce45be241550424d178be000001b9bcdd1ff14dce228e69c000003bda0e99f96bb21ff7614800000783502af80ec1bcec87988000010459ccd56f8e270354787000002310ab1139a1bdc897b7d4000004a36ef2806e86253f87b9000000a1a9107cc4ede2ec378e400000155afc4fde681d35a111af000002d15a79e6f23a1875e77ac000006119652e1741e05628469000000d02212b3083864c0b14ed800001c8232f51384966f580298000003d2fdca2c529aa61a5b44c0000076d2db48f40dbdbe1a9de0000010b138ff59302ab943719500000231088fff3ee5ab40498a0000004b05d7bb90bf2e9613942000000a7abc7ab16752960daa57c000003464ba05cb8ac9fd8350d00000068b79aebd733bc5aa57a2000000e733cbe5ed2dc96bc8af4000001e23c65bd7ff5d343845e800000437addb16045e27fa26d1000000912f759359ef4e36ee2620000014458e9974fcb1666ced34000002a4fc342c8c3a9fe79cb48000005f89c04577f986d85da21000000d4e5f85c8b13b0c7848fa000001e72256804af5139ceb5040000048955386ecb9cc7b41a66800000f42c01014b0d87e16fcc9000003f9cec130fb08f084f2eb200001034932910ae80e8f78cba400010d5558fd99d79f1f78668200003675282ad4d33faf20aed9400003c4a1d98c8bb72a6eae4ffe000080dcafc0c727f3b8d20a4640001104a11505c7d06a267510c800024bb819a8311e75b99829d90000506ebfa21a9bd1e1f3d216e0000aa5c635079c6a8c694b4094000174a1805a9eb1b2a4f7470d800036fec83e843115e9501398d0000780a49b2d66bb6eb15c3b8e000104ab0e1fe155b28446853b400020f25c31e1a0faaa1cad9568000477bf2dc64554eacd16a5dd00009819ee89bde3511fd6e97e6000138c300cfdd0b548d521eb7400029913908fb63a46fc31fe6a80005252d40512977abad8693f90000b09c09e1fa6266cd64a755200004271498fb4baf5fd86f065000009d907e3d9f18cd519f943e00001759869d861b46cee82c96c00010c4eca15299271b3ee4949800036408a57db1fb9c03b33eeb00003c083f432dabd897342e235800080580e1c17517ed852802d700010f41b81c156118301e56202000249800e4843f9866e10786bc0005022d6374e5923816f0adc58000a9a649727a3a9af1286d474800173231571222db089e9d62110000c1714fc8e2b65218707549c0001a6de7028e5692b18cf5d2b8000de83b31eb3941043810303c0001e5b2d81e3416351f93edc4900041e5718afc2b4ade2b1bfe520007f889940b5f6559bdb066b6000115feb7d0b1e597122ec37b800025ac70fa7b20f796718c88630004f22489b3ecbd72e5d6bdc28000a84059fec2858129555d9a300014d2587fd504dd1a9e33dd830002cac16af7e0a5acc5a3d568a000157746b8cf63c8f04ad2583c0002d9cc571160e2b38d2b5d5b800060d3807fe211ad756887ad50000d21ba32333322ac6fbe6c060001b5539582184cbed1aa18c8c0003afedd1b90cda831648cd1180007a2137184bd179e8eec2f29000114335044fe5a63b62d3354a0002485fb73386f2b2b8103a5340004d2f9f6cc23ca99d5f8a4208000a67694468c01bf4e3c00eaf0001655000732a80c8e86fe3faa0003105a15b50c677ecfff0729c00069578611a1f0deb523b970a8000cdad9b12c74ae3ccf3628c70001ad56dfe0ea70b76e14e00960003d088a480b3a8c261273de9400082460f4f0ec4ab5dc50c0fb80011f267e3f84bebb6259b933f0002658845c156cfa94faff9cfa00053eaa9f6b8e36b7a799503d4000bc8fb63f3856bb4f8e2ae9a80018f0f58d0b827e1e566c7d39000367fe0e9ba22fde6b93d7c6e0007aaaa7749333432c63e2c1140011b971277a4ddb3565e3bcbd000267777873fda4bb9314caffb0005a5edef8aaa5f5e16359532e000c7692c2ff7405e3cead788ac001d293968e6f8d7bb5338d27480045c0ca54478eaecb8cdb9eb300108521ea5af34cb079e01b616004575a1e6bc4dd472e153a3224011cbfa84b5949e1f3ded3c35f8000000e02285de3796efa9164e00000021c2b1c1af8d4d9162fd8000000516dd35a4616f99d8b180000000c3952114841478dca622000000237f3b6c42694a5b10e6a0000004d79e807e710ffb0a0a500000009c0c377790573bdf0a8c000000155d742c69dde637a587c0000002e8c1f0c85e10841cbe380000005a8ffae551da8140b6270000000c6389c8342302cb613c60000001af6c9d18e5716a0b31c80000003546db3c001c395d3180800000073ecb9a79d6d3099c6750000000f7469388a412bc2026160000001e0e9f0276f479d04b544000000401df48690d144df98a4c0000007ee7bab13d5d643fd8b740000011137e0cd5d3ce81d5aa4000000230c0640c765f9c8f514900000049ec9ad6c1a606e86d4080000009efa5ef24a87041afd1800000015a58028cf4703e1da15b00000028ee5cd4d07b8305a2058000000571c22612972fdfd99338000000ac7c345d47f9ad22529240000017267eaebe22cf8745886800000325d0992c680e6e18ec0000000063536c4e7a6b9175094e8000000d7fa805997b966c705a10000001d3251d848eb037031f4b8000003c912d7de1c2fad1526a2000000835a353bd919dd3537c4a0000011b79a542bc530801732300000028fa22a53227e366a96cd00000055eeda40ccfbc3fe471a8000000b74a0c7359ca38a6688320000018b5bb1176baf5675f5fd800000350a8b3b6e2637b2d2d8f0000006d8ecc0ef82548584b5b0000000e8f215b2b6001e0ef4b58000001d3c80e6594b3241c963180000041efe1fba621a52016d190000008abca90bafa312be1436b0000002a902b098f1e850468ecc0000006323f7731987e310c8890000000cf2aea549dc50b61494a0000001b065faadd737c21fea6a0000003bb356dd5503f92b1d92400000082b3dcc9de41f4247bae800000114375ca119075bb32a650000002480d0b5279c79d16f4ee0000004f4f230b676cfe7d47884000000b5914016808ff611e489000000192834f2d77a57ad19d8c00000035f77195ac8d72f1c84720000007b360b153c26f1cfb865400000125ea0d849e2b0a92946c80000033be1792183720c1770be000000b572d33bd7e54162fdea00000022e19fb80c22ddeadff99c000008f04a73270e304d98859a800002fefacfdb8ba7d7b0960d80000073a01cb8865ed28c51dc200000116f27b89a941ccaf524f60000029ee0f653e5d2c3d4d313e000007a12d627bddf8aa01ce784000010abb841346cbd05c7cd9840000267ac7122d27bfd71ad1be40000544b4c886de4a09745253480000b7b33dcd8bbba3183cb51c000019bc8ed1411150d38cb30d0000038004f7bf46793f598ea384000077794afada5c5698ab0d5400000f107955bd37da4db6759dd00001fc9641939a10c02d1a61940000446a44674a82c665bf91a0c000095387522ef447a3bb3c8ef800014aaba5020c93f9d3aee85900002d00ccd80ad4dd881d137800000617bbb8bf9aab3ee3ac8d900000c4b750c0a0c7350bd3e09480001ab6cb4d7bd0fcc88732269000039c3f9c55b659387d9cf546000031f478d433272470b7aa6e0000076f768d9874e177e3d49bd000011a3e84da5f9c30af23c8a6000029cde6c44257c57aee506c5000077d1e8cba172ddb5930dcc8000101ed15d017fee348cfa3140000081a261b7b1805c69c55cfc000011c4961d42fbd4c1719a8d2000026c0318483871c1e960468c00013747073b75b40a118665d300002aa0fc00828ef1f95be632180005cdf6027ef5fee180a52b6f00002e01ff14809b54f7749b260000064295f42c5a5256208821400003416a4904ccbb61908ce98e0000714dc5fb9bc228b3fce5c980000f1b850ddba6f3ff16ca5a280001e2e54a71380dba07056a2980003fb52d1134fd16c151c44ed00008912846206b027a8fb75cbb00004655b0bf278187c2277039c000095cd99c9abd05d9105d2b180001288df6b84e595cff4fbc80000027d7ee540a061c24c3f3b50000056c3a24fe67c2f5ff3e14a0000299718fc5163fc8b4dd66b3c0005a8acff0b1cb8cbe61b361c0000c4101812f0d7f6e85c6a58c00018fff38994d634ea125c1130000365188af6017f6c83568d310000756705187edcf428e68e844800045d2e0c8afa84e94ecf72580000928b5d450aed59dbf279e10000138edb34811fa65cd7a8c2700002a41420ecaadfecbb60e3a200005ad7e4ef8ce12d105af36320000bfe7c99797268fc8f75212c00018faae7c8b2c372ca3c4357800031dc77434be54cfb1cea6ec000070bfed53a9d9a9678228f8e0000ed71e475db39be0ae36f0cc0001fdbad6dd25eb3d6ae192dd80004a4ad557c5be7b013a4347300009eec9f42cb27339cefdcae600014c4273d7255fd72bf99e9140002ed0c2d2c048f5588b9622780006bcce8fc5156f5a31a9063e0000f33c1c154742d4742bf535600020d4ead1aba68f9ff57615c00004c0633dfc66b41015aeb2b00000a4ffdd8b17bc2c3481d5156000183feb6e4afa4cca6d60279c000383cc716b116223959244b7c0008173f2724f2bc01e2a17fd4000134c56584124bee0ed84c7b50002e126bc28d28cb51e002c732000937f7dc2348058e6a31c3a1000196175a48a2a7930a768ba090004e98b4c3f5f560aa2cfb72ae0014515fce5992ca9c5092bf6220000000bb2a3a5905ea66b1720c0000001bceeb93c6371d981d458000000506e21a20720fd233f1a0000000bf49c86404a4e1208ca10000001c5b39b57b122f496a5fc000000001794bae2d262853e564000000003381b9a13497b26692000000000705404bd0a2fcaf2790000000011dfbc74b8c9409bd8700000000276bb2460989a456bba0000000055bfd06f9ba8327f45c00000000abf7a831d854b5bbb30000000017c1184bb18a0a8ad2800000000401f340fbd8252ffbec000000009f9c520428a5590783400000001adcf633acdef37cdaf800000004c8850986d9a79fb8ec00000000d89080f01b52bbc4a54000000035382883a220590334f00000007b4104784231aa842cbe00000012a2b7f32518e21bb541400000036f12f3fd4d9683f69364000000841f68fee5c55593b11500000013ebc7f65997ce7e6d1620000001f7c34b2865bfc08bb2438000006a8994b7457ac5b8031ad000000e7ef63c309b2f3e33fcdc0000021a8590554ad92583a1af00000050a3f2a59a30ddcaeff2b000000bbe34e59b2d7cedb36f89000001a429f606f604377de7114000003ef2593e6dc7cfd439b82c00000a07af8e4dbdc7d156cd40800001ac470a3ed8025da84da81000005265e168a7ef5f7f7f837e0000019cf13d906e0ef5fff4ff80000045fe3bec99b6c78db3d3f000000a4444461acd3bbbe4daa6000001a417ad530ed4be51d70bc000003906aa93c33100b1d49b380000095b009e1e8c5485c40893000001695dede2b37a8f7f3e73600000382efb3282669426c4a32c00000913c624239638f21560ab8000019063b68a3a4cebf098e17000004d953b876834325583d4e600001408fb84e7d3abbfabadebc00004bba2dc84150cd316fad9200000b74e229c08becb1428459c000021cbe2c102ae36eae362a28000051578b519b83b6511f072d00000c46a62e1fe798aad0d6152000023c4f85bd0eea2adfc1e34d00005304049062377c435b930020000c51d2c96f93b1f2f7f1b6cc0001d0b724f4aa6008e673cc45800042636b8aedf20d19a46652f00009a3772cc068c987036e76e6000177f9a1178b75a0deab9b394000a0052f7821df9c4a0e555f98001f4d4719917733f5147b89150008ba13bd8f945c1a7da0554d200b90d519b6b0dbd5fcf49bccbc000142d9b2fc17dcc7515ead1a00003a90a0db6770f4165a3062400008b0b0e0db6f3ad010ceef9000014b1532839188096e8e79b08000312410840536ab18391425e00001b3f5033fe69c12ee6d4c2f000041a5ce6721e50815d74c80200023baad1cd8fe4645c9dff9660005330a4b742c8f0ef185c9c38000c7c947d5c5a63a94df893cd0001bb6222f8025be242744f1f600041d55f007d1c97ad01621be00009ab1f3115f7ef8ee8b373c440017918ace9ee4ffaa886657fc80010ebe44e9132020255a12aba000322eaa1d67527573ad3f6ffc002819bc1d295483321bb5a58a8007da327c75620710681db67ef8004f29cfa8706842b6526835c2000d6f4c0c49d39cf27f4535354008ce6602ca79da47cb2fd43570005407fcdbc7494a50bd23cb73000cc2e6c36d88c8759e23e5cce00215ceb754e5221d994ad5cb240056c49915f9a40f9ac4c3a7f1800e63c0427f7b6c1c3738ab08f002cd7adccecb3b30c988f156e602eb717b331c081c8a4eed0f9240000067a74299df9b3707c2d57a00001e6e38b85c8566008b147d8000082c026b327ff7f01c850f2800021d0f22700bd1ca065941c3000137cb85df62e7dacbe50abfe000905d980c99533ab239779c4c002a6df1f1bea7ab8b89d0ae3b000b662b69968f5b053948b2f4b002f2e0b80a8084c5992cbda9ea01b34e80095e3bcb58a1240c94400001adb29d56c0b2d1ed71370800007fcba23878a260b7fb3bb40000227e3c005ad4b02b832eafe00008f0f96e5e4aaf0a9157a45400054340888fd8d8ce35133b20800256ab276454a96386691ab7b000b2475247ab11af35f1dbc5d0003024a37e2424fa84c064a97f400c7b82bd103550781896e16138075c5cede303337ff05825af04000006f4e6932070254dcb4227a0000219d16d4f1fb637095135e0000122de02166548ef5f50de020000b6e45202461701c8ee636fc000199dbdf526b9ea2271a87ed00009b20ab3efe204ce62eead63c002eeb526afd22146610a02f2a00196a97e8b3824e86258e6a73e0100083886ccb0f8f830ad50af000002f7cc9d808fa2461474bc90000167a0bdd9d097ea1c4d056a0000012b8112d12af00e496a43c0000073430bfdd9b2bb2835c2bc000013171e3036cfaab59d21d8800005df878c80e05822efb5b9b000019b0c2194621c85de4b749e000077d56800a3c9aa622793618000320f9cc8abaa335e34d761d000068063aefcc61b20f656bd3c000282c6333810bc3c183cab526000c606b6f82ff33c576dfedcbc00362a8f2ca051a3e027e63465800fd13b73ec293b3b25cae7eb2008c5b7e283e56f2bb2bbcffd240000025ff46d709d32ccffe70c800000ee7d6d24561719cb0ea68800004aec1adf7e9bbabb280463000014a4d3dfadaa541dd116aad000078eddb35fc0a3f853dfb50000037598142643ba8183b5e318000069957e0afddbbb950435ac400029931fe63e5da4d9582320ea000d172176465cb5a369affd10c0039c20274429015d2321dbe10c01533f9b6b87f19ce0b4d32290009b801f805c363a5340ef73e6000000268e6b53ee4857d6cf991800000f676f1099f68e29859121800004f5e5e8f1001cf7306331f000019efe9bc06e422da4c9080e0000859dbcaeee6c96fe57a4bac0003e1c6df1f9c5638cd056cb280006b24c1262f55c51aa2ff84c0002afa40b7291927c54f9364de000de0e40d59c07cbe88df3ca4c0048b06de134870aa478bf9f900017788b1d9b17342c83da9d9d600aed94e5a96d845369c1260afa000001e513b9fc3cc4794a14b980000047c69ae9288b762613c8b000000cc23ba3c1aa16624c56ca00000138ec7e8695ec16ed060b4000004f349c5b212854bc06424800000fe707d4878f5c745c433a8000060d68649e383484284ce6500001c35df0e8980462d9de8482000095bb82b14e5f81f5487936c000469c7fe94ada62a5e49a0d780004556fa4f1a19eabc3a925460000c728d331eb6fb717d88e5ec000237289c547e0d56578b46be8000365a0220b067e75020e4aea0000dc9de7fcef8d5ccc54e9d2a0002c616307679254982ff18d120010e1c58c14c954f74b8736814005177a7f248776aedaee9486e801a5eb4363b76426563611bcd500c76433451238d66a942d9ad2a00000931e633975fe5fb46a7ca80000049684561968cc44865b49000000ae077ba1e4fc8e0cd2bd20000013d65a26db9956f238f4dc00000581b9bf1c5d4827e3bb908000015bcc470dc3032169fac0a8000020cd4130ea50557e65eaa700000b3466e8cccdb90d4caa8da00002bfe24668ddbc5db724c88e0000ab8cb9407843924b588a48c000382d69c88640a1faa1ac4718001484e169a00b83a6fcb1903400019b8a4fd9513a36cf8fd23b80003d005c8ce13fd08de05177b00008ff3f1526b085d2b8d8d2760000dc868eb92493b04bc1266b80003d61b0e12a472e1fe5695208000b722155e982e05ac413ed518003ed126867362636d0987d1f1000f6b6950462d0c5408d2cbe43003c6de8dfe289ffcbe62c3326a013eabff47f7371bf07d87763200745bbc3abee0990492a359c73800001d4d4f8942f9cb041c4474000006993879a6ce53d950b7cb8000003c158344ff4e130dd8a4d000000a0ef632a6e9f63ad0c482000001aa23b75b81671fa113af600000b331d000ab62b41b0a536c000010e6395c62c0f90a09a76c800005e3b0ed0cf98741cb03a5c80001bc3dd4760e0327a314eca900006f0d3eab569784ee462a4e400020e3b4bb16325bf15201321c000c42198cf03da60b288e1a2b0000a85684c78c9463a0fb97af400023ef9ece8735dbf80653266800037e9453be1e1f0d5bfae8720001797d3d3f242571ef856eebd0008224bbb759c675d1765ec6fa0027022132f7b4b7da12bd86a50009d17b771ff5bd8ac3b2a0cfe402ebdcbd1ce68a410efc11bfc901179ad217178191af69bc9c615000000e6ae820648509f035fa88000002252f8e3cddb82c4d6c8300000051c184e25cd32ab2a3d9a000000ecc27f11926fce685e9ac0000029a6ad42ddbfa23d4b5d680000062aff59e56541def5e121000000001b02e5eda5b768f7b70000000004349a220c4299c0c1e800000000a122f7f6661920507980000029cff0447ddbd119bbb4500000065222585e97d6dea9546200000129e6c0653e1e21bc8afc4000002ce31ab317a9240c8778e8000006c46ec833173a5622f361000001055a6217c705f51e40536000001ee06afbebc104105c90700000050a05821a1a51e58efa65000000aa5f0e4ede4d389334188800001703b54e68368c383b616f000003270e020b51ea9ca73e82a000006df3f9f22bfb95c4ecb50c00000eaf74093301404b74136f800001d0e3eb57fc6d7b8d5bd01000003ea9e649ddf22fde4b9abc00000890da8035d791983c2a14c00000ca8026a9eee0d9a76bbf0800001ab12cb0d7fd55c74b42a600000397fa12b173283ca315064000007d8779f63799639cffb4740000110a568397d8ebd0a11b5b80000244bb7cd4aa66e568c4be00000047da49c2f2acd3184cf10e000009a686292ca93ac249628c800001503336db245af7e4d7fd5000002a03b247bb736c03a4db77000005b00908158a14705c4a60800000c16052a9cc26fe522f602c00001966879332de2ce2135aae800003668b4b67485adaea99fa10000075f86703877e3dfe774d4400000fe7c4b9da9f5fac845b00c00000236a38d871eb0c05c658100000054624a5d24bea1ce0be14000000da07a98c3c331bc20935800000216957cbc5dd1e7cff5510000004d57956269fc3ab882b97000000a159fb0d9d20ae964b2600000013cdec7d16ef4b068bbcf0000002d9112c3d27297df8ed8980000060316f9c7a43756c18e93000000d0c95190ed747bcbfe530000001dd4540bec5b13f72b43c8000003e8141c390bb2f1fa3d710000008d74344ad6e8c0b17824200000154aa0bff0c119d9e65b460000032b3f58da5ecfdda3c8a4000000b8d6b3582a347df6323d4000002f07124abec3c9bbb32c7c00000bd77422a9f528146fb7026000057a19f3f81c466f198b63040000d40438eb616784152eebdb8000270ec9d7b437b4359223ea100005e3224eba2d09d7da1367b20000e34efec66cf550dfae92904000224e6b1e56cc1f834c5583a800055ef20045220d4b70e99f890000a96ce9775b486b1f572c301000166108f035c0fec5606bcb460003061195ec7a42e5e0f831fdc0006a0f9b99847180133fe5eb80000e7415cea95b362617a2c3f00001ee493353ff97ee24d467d340003d1eed16401cc993022e99b000083d97ce418062714a6dbd2f80012074df0a719717b2adf40b300022a148e27cd4759a890d88b400049160d85e7544cd5be9d722c0009d811694de0552cf3a39b738001580c76901afd602589a2cbd0002eb8cc1243d7a41e5d0c3cc8000638e7d5f35b4295f482a0fdc000c51b6f5538a0f8650f7aca80001a7c4b330c6799f29c0cdb9300039b4916d8c60be6cdc8fc19600073bfd4fb1f20a1b53f8581ac000fad296b51e4087fa96df0da800215457aa0c04a5b0614f93d1000461445f3793380712370e57e0009625105798c7d4d01c5081d000145d23b9ed18fe053927dec80002bf549b854f6e83c4c272fe10005d2341a0704336ed2860234a000c51a0423fa11c550913083ac001a9fa4f80a3a0ee7a2161688800393e27982fb19d803b7f1587000717efbe9facffde1ed54890e001044fb8327e7939e8c119da240024b87569ff837d7489622d4a80056f2963eecaf4b850e4ade7c000b95b7b26629f068fdcb95418001b329d9f735d0369b4493aed0003b6d622f051668d675bc24f0000855a93f08cdf494976a9e87800125d5f9ce42fe8cb9a398b8880028135196ab754fa7a35727f90005a0c1cef5515836e284313ac000cfe68e87feca993c2e528734001d8c930615fe3b8e2f066dba000420cbb3681245bb4557ff36b0009612ca4c496a1e3da9596f9a00157140dfd6e954b0747e9ff040031b710f4eca432599827eb4000071f7d3aab92f4b0eeffc3646001a63122271eaf4344e3c37fc4006c5cc35ec5e6c97a9b8d47db801c87a75b6e3d9103fc96e4f628000000d3598bf7d5b862cfd5388000001f8c32d557af13b7ac9730000005c0ae64a7b32ae3b0e9fe000000dab3ae6b6b10366ccb0f4000002090a993af168f341005b8000004d5b31c0fb101d1ff19b5000000001bd8079850b5ec78916000000003c06383de25951858fc000000007c3254f7c0051661718000000011056ae0107f1c69248000000001f3ad6f3d2b5d549364000000004acf3912f49581f65500000000086e98de2b3ef6b0070000000001430ebaa72bd648d4a70000000038263d49423e5f8426c00000000862786af48ee34120740000000124f20cda18fc6a81d6800000002bb554076c94f7ca522000000006f96fefa952cda6469e000000010a2303e99cd089e3db40000000274ef58149e12e8d1c880000000a86d7ffb1733c8fe76100000001874a53f60e1b463c9f40000008ff71b7fd3bef400e2afc00000203286536ce6f50af22628000004dd3ae47db72d35e4a3b7000000bbc08d51fe77a3b1049aa000001896d734e63c52b9a98f0400000429c74319e7066363e6d240000097d539ba32ad142254b068000012967ae46cabeab343794b0000028390465f55eeb1d5615d20000058537c4dd8e171519da9bc00000aef80489e26b49823e3378000017a51a48d9e9f1c75840fd0000033df9d3172740745f7f22a000006832799cd51041c6d154bc00000ce1985e5a87315eec10e9800001bd24411500e0bf01092d7000003cffea8d5a5b67384d269400000781e1c4c4e4905e09006ec00000eda0081639b5c7665ec03800002012a97ced95504194a18f00000463b050b29c2933159ab6a00000675ba751c956de14179bc000000dee48017afdb812c0eb22000001e79e616aeaec699e26d5d000003cf8e04e712eb9487ead8800000835f0a89efc3a7f90086c8000011f0844244b50255769d8c00000245e34aaf9ea2d31ff9556000004e421d194db1b549f7809e00000aab88044646c8c8db83e2000001d0ffa48acad19eab5fcb0800003dd8c8e818588496f9535f0000086aefda1388ab7b25284de0000111041c89e1bc723facdff40000251fbde8346795917665fe800005059bf1f85ef4ba410460100000aaa367c98b7e2f9085cdba00000110be667f79c9a93096e8800000286fae5c356320b61a31300000052a10233002d0d39f5682000000cd447d2899b595d040154000001f489ce594b92deb4d23380000040c348a46432da97cb8da0000009cdc7c475983db0959e1e0000014db579423ecf51457094000000302d8054da26c1fa8a5728000006a35c16c53734ef0bb6d9000000eba44f530fffcb74466520000022fb721fd2bbdd7016804000000522148d974fc5c2073690000000bdf6ca0bbbc17b0e0dde1000001bbbdf135b648dd3b43ea00000041ac6ccea70375cc35d740000009e5ee587c7f98b8f5139280000188edcc2a585aa36aa486000002947558e965ca43fb5dbbc2000000e94e878fab55ae4ea2c340001274071e2b820772ca3871580002c9bdf1489cdadfa71ea1a100006b8e9956736850a5c05ceee0001152204ec9b39fd0aee34e9200028e5a16f91b11bb8ed1183500004d3c180dcbb95f91b4d128c8000a71dee0acb8360c57042ce900016f3a2e7f3b4b9a9fb9345ba0003074bf0dc1d47ba72484b7c80006a58a5a7dd47359acf113908000d4397f33a2565651bf0a7df0001cabbefc7008843aa8c4136a0003ee07991c274f03fbc8998500007e4df58f47ed5eeec641ae18000f9dae716a833ae0a1ad130700021bb8fb1d27bbba94c576f4e00049e39e361f290f48a55ddb340011cfb8f94288cfa9a9211e4080026c429b66b643067ff79c42000053ee21af1287547c716e5790000b0984abf1a612eaf21150d880017a65c1c4ff6c529541211dd000334f14dfa0e5c793665651f60024cdb1bd323912a7d37eeb9bc0056e33f154c7d3d31fb477ddbc0003398efe9cb250f66a94534280008e1164ff6a2ce266a2a4d5f8001b731c1f034842fcdb47089200071306f40e5870a532e348b560004955a52f531402e9836696d0000af32b3a0113bc1337d12fce0001ff8aceb009cc3ac7466cebc0004bff439a9f3e03fdce3672f8000b5231cc7f9d1147116aa5710001aec3b53ec2e713f3f44581a0000f5d880501c7c787dccfe39c0008abd5a01c73168ff102689d40014795f084c35533457b0943980026779d2ff76f6a4a5cedcc2f0005347ad5b85b45364dc07373a000b6e7b71125639d69dbabec6400169950d2affd28b6409337b480030e49f1e9301a6604cf46d190006b4e2938ab83bc1954fe01ee000d47dc24e23a4a6e8c6647e44001cb4fa4800831a9fbbedd09e8003ef4bf1f7ddd99a9c8ac2e7b0007e83849e995337345894f2ae000fa44f50f476deeb45999d12c0021c9bc7d2ffbfbcbe5b214218004a024d8f6d87cab2838a2ca5000259deaf3c21f7ac91194ad7200052589c6a580570fd3c2fdbc8000abffd10ad6db2e4b2ce18ee8001545d246d989665e220c3f360002dd9f57d2dc784fb7af2b7000006439cebb20f524df3f2d22c8000cd5c86357c408d6d0b4b514800196838370ac13bab8ffc05a600036b14f9cf76bbfae24735dec000775e03e02b7077235cebdd44000f0bab150d5e6ceddd216658800200735ae660ebc3d8b3cd16e00045cac86b2f0b2537e52a25f20023ab16fa41e687ca0b8d28660004da1b66d7d36d84804b3be90800a813505ebc37f23ca74d426b00161a488ff137c9868194033fe002f5c452f2a1ef91b419ecf3440066bff559deab23408142db3a80036bae9271e4c12f8f038ef7500073e6269478b103c81779a07e000fabe469bc614220f961ea2400021c1a02092318a8fe235c61c8004b580fafb040442cb8337b38000b383544acdfa538346b90786001c45982a8df1665d4fb2e23f20041bf06633f0b1a2487a8c8d40009e7a5d12d0ccc1bd0b26514280171fb7a2369e74215bd41748f00368f95d075cc42b5c446590a400818d26bfe72c53be4f282dd30040c2a07037ab654c339d9867b00ae28c159c69a8daa5a769d96c0064cf3c3ddcdd9cda61c29a01c00ed4467a2438828f954ec94ffc02558bc2ecb7f0fc10cf5e16d6005ac7dd3cb524179ea5cb8759300d7bb6bb3017aef7ad9904e99c0926e7a84ad243a5d7814422b301934a2ebe61a90a28b0d20ba0404a824c7ea5537c563a792bf81613369555e62bb7893bdf8f008440000023cc76ab4cffe08a2b3c500000056c61dc23776174f723b2000000d19a63d8becaa00781584000001fb3423ea50518b3017808000004c87880f470ad208fc2e1000000be6af906a54c380fd62d60000032983862ad6aa1f517ba340000c40d90b91274b52c5bb8fb80001db2177dfa067868398a1c7000047d6cb9ede3a4d4e548998a0000ade9e547698a919a84d194c0001a406ab17ad4c823089208d80004913c0e3f1145e5d88950070000ae7e003e546a618c3c100020001a0744eabf4b63a3845ca4e40003e271e46155d641d7a274d3800093eb77a33211517a92ce4ab0001612817b68b8f3f95084583200034888e76756fb86ef59f216c0002097ffc6c62f3803ae09e31800086939c6546cd3f3fa5704d90000002cf973384e1916f9ba76a0000006b56e85e242abe9c6f3a4000001006a385e2bc79ef949cf80000026425e6389d50df4444650000005b4e47e61a87b22c06f62000000d9b9bcd23918298a6ce54000002597dacdbf826aa383be680000051edcfb8a5bcaf0cd5dc10000000018b0d6dab80851785c200000000369e9e708926678ecf40000000077af0a627a4b7db876000000000d9375b828d977505b900000000208e44f090342f0dd44000000003ab8c0bf33ed6d7cbc4000000008cbb092d3d292014d5800000000fc9ed260a62dac22d60000000025d349a07376ce4d41c0000000047681724ae5cbed691400000000aaeda34506d66d35320000000013335ae9ee94b226d63000000002df1575c9d0980ed6de00000000527f7dc046f2ef5cd6000000000c556e29e0b7d3eb502800000001b09b78995d9506f22a0000000038be055fe780cb1f5280000007701ea3372e3e9dd76e840000011c0d6c01328ebcd7f4408000002a69a63fb46db40719a5b0000006543000a0ea39416c01ce000000f1aef696b82e7d023f404000002405e978f39c88fa513798000006389d749f6a8a6f58d7e1000000d7933be17e312a62e887a000001e637274838ba2b9cb84fc0000048c413daf1ad1627db8740000009bd994352f100ff584445000001522e021a8f77bc1e1deb20000029c9a8e13ac5e64dad9652000005a85b62275a53ecfafbaec00000c23f0c8b4fac07048ac42800001804df2c22ededf311f6110000033feb7389978f4fd70123e000006e7d564b4ba2ca0f9ed5cc00000da9dae3798a32876afda4800001d93f250ff514d28d0a2d10000040f34aacd61c44707bbe4a0000080554241b68fece305de900000112b8f9c63ef16dd7d8bd70000021f60e64d46a4e1ccbdcad0000049706017116cc68f7616920000091e0be8c4212393da51a1800001381bb03b96dd52adc9d39800002697c8d73f269404e9dda200000535ef1ad5c79b28ad8789200000aaba622754bf1b25d30a180000170a8b90a4245e8e473aee00000327d389214ec3dd0bab5930000067ab0c158d83a2e989592a00000cd18e2a066cc602a3c15a800001baa66c3595c56b03d4192000003c87c39003557f5436425b00000755d2e60587bd02108ee7200007ca80a6c3c27f200436e6680001299968a14b5f81f587ca9900002c72296b1d1187cfcd99aae00006a24b551112ed3447f9a5240000fd67e98ea160da2470c6a8800025c8249c2b0ec154679b07100006876ebb087c90d326c37d6a0000db8dc12be29e993c9b8b1cc0001fed12330f903775e3bac3380004c6f7e599886243c4c858af0000a3bd1c8eba455a1055bd30700016360566df15046d60fad0520002be945a68ae3920cc634f9600005f24c3bf2e1d48d67c991878000cc344f0c905c19aba9bb125000193fe582834b8b09499fee6a00036abfa8e98672bbf11ed6ca400074331839deb6869ce9a45060000e5e7e084387e609d6827ece0001f1d006f094867766f1ce70c0004457d10629a5ccdca33aea5400086fa21dcaaffa053716cc6a00012104788cda23d768b8f76e200023bd99e62723bf4210559d640004d47a25f08bce2e4861561640009eff57d6c722be37efb1e6100013a8ddf58645878a432e8f1c0002a7d1ba0add607925865f42c0005d328d8913d97eae51de8cac000b5d12e17d58bf09dfb0721a000167c4ed9fc4aa064be50dbd40003091529f3c7f7d1989979af80006a7648a391181efe6db4df34000da9e736bb53f61b2409a1de8001b07f325c4dbe84c30be930c0003a5ba599ffdc32b5fe58fccc0007fbb4204d7d2b4b1028c8bec000ff99a13b0bffdc65da9a96480007ccf783cce11ebdc7a6e262000129f7a1babfece820b3ca2840002c803fc2c5ce70f1863fbd580006a4663da36b059340aef4bf0000fdf2ebe5f391a2f6c1bcac200025d429f9f16121343dca566c000689840faafd3ed0a48591288000dbf95f3c9a2549683a50f0b0001ff7475d654215e049ae59a60004c87fb56c42fadb1c68fe670000a3f19caa26cc845e0793a61800163d265aa7d84fd7954b9cd30002bf75d0d84a471188f7725bd0005f4353dd192d957109f79656000cc75f70be6ed418f9342101400194803831b2d0613920adf2080036bd92bc305c8f1f15f061d70007458857049f4f77478d63a7e000e631ea649c2a9b851e8dd694001f2708626e93d9db33b2d4b6800446de189f8305d7e6e053e65000825e03d1cf96aafe54a6d6560011a2512d7572fb78cfcaedb500026b79ee75a0cdef27864c7388004f5e9a1750ffa63e03acc4e10009d043b52159181b40fc3d94a00153830d0cff479905d6892288002e8919ed1158673f4e398c5a8005b06131fba64f5bacaae934d000b41ccbeab6b52f42ffaaa5da0018508be9668f01f4036bfc5bc00354c7479372267f63560b5f00006d72cb87b12b6f7226246129000d885f3ae6b7ced00c5991092001d37548540861d6b43a54b414003ff47852e7cd9aaf0d5d614d0007fff50f1d1adbbcf0a4264f70 i⟩
def validFlat (i : ℕ) : Bool := (flatRecord i).ok
private theorem extendFlat (p n : ℕ)
    (u : allN p validFlat = true) (v : allN n (fun j => validFlat (p+j)) = true) :
    allN (p+n) validFlat = true := by
  refine allN_eq.mpr ?_
  intro j hj
  by_cases h : j < p
  · exact allN_eq.mp u j h
  have hx := allN_eq.mp v (j-p) (by omega)
  rwa [show p+(j-p) = j by omega] at hx
private theorem flatBatch0 : allN 224 (fun i => validFlat (0+i)) = true := by decide +kernel
private theorem flatEnd224 : allN 224 validFlat = true :=
  extendFlat 0 224 (by rfl) flatBatch0
private theorem flatBatch224 : allN 224 (fun i => validFlat (224+i)) = true := by decide +kernel
private theorem flatEnd448 : allN 448 validFlat = true :=
  extendFlat 224 224 flatEnd224 flatBatch224
private theorem flatBatch448 : allN 224 (fun i => validFlat (448+i)) = true := by decide +kernel
private theorem flatEnd672 : allN 672 validFlat = true :=
  extendFlat 448 224 flatEnd448 flatBatch448
private theorem flatBatch672 : allN 224 (fun i => validFlat (672+i)) = true := by decide +kernel
private theorem flatEnd896 : allN 896 validFlat = true :=
  extendFlat 672 224 flatEnd672 flatBatch672
private theorem flatBatch896 : allN 224 (fun i => validFlat (896+i)) = true := by decide +kernel
private theorem flatEnd1120 : allN 1120 validFlat = true :=
  extendFlat 896 224 flatEnd896 flatBatch896
private theorem flatBatch1120 : allN 224 (fun i => validFlat (1120+i)) = true := by decide +kernel
private theorem flatEnd1344 : allN 1344 validFlat = true :=
  extendFlat 1120 224 flatEnd1120 flatBatch1120
private theorem flatBatch1344 : allN 224 (fun i => validFlat (1344+i)) = true := by decide +kernel
private theorem flatEnd1568 : allN 1568 validFlat = true :=
  extendFlat 1344 224 flatEnd1344 flatBatch1344
private theorem flatBatch1568 : allN 224 (fun i => validFlat (1568+i)) = true := by decide +kernel
private theorem flatEnd1792 : allN 1792 validFlat = true :=
  extendFlat 1568 224 flatEnd1568 flatBatch1568
private theorem flatBatch1792 : allN 224 (fun i => validFlat (1792+i)) = true := by decide +kernel
private theorem flatEnd2016 : allN 2016 validFlat = true :=
  extendFlat 1792 224 flatEnd1792 flatBatch1792
private theorem flatBatch2016 : allN 224 (fun i => validFlat (2016+i)) = true := by decide +kernel
private theorem flatEnd2240 : allN 2240 validFlat = true :=
  extendFlat 2016 224 flatEnd2016 flatBatch2016
private theorem flatBatch2240 : allN 224 (fun i => validFlat (2240+i)) = true := by decide +kernel
private theorem flatEnd2464 : allN 2464 validFlat = true :=
  extendFlat 2240 224 flatEnd2240 flatBatch2240
private theorem flatBatch2464 : allN 224 (fun i => validFlat (2464+i)) = true := by decide +kernel
private theorem flatEnd2688 : allN 2688 validFlat = true :=
  extendFlat 2464 224 flatEnd2464 flatBatch2464
private theorem flatBatch2688 : allN 86 (fun i => validFlat (2688+i)) = true := by decide +kernel
private theorem flatEnd2774 : allN 2774 validFlat = true :=
  extendFlat 2688 86 flatEnd2688 flatBatch2688
theorem flatTableChecked (i : ℕ) : (flatRecord (i%2774)).ok = true :=
  allN_eq.mp flatEnd2774 _ (Nat.mod_lt _ (by decide))
end Iris71.Geo.Radial.Sea
end
