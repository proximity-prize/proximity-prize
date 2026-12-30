import ProximityPrize.SubmissionLower.P16PlaneGuard
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
set_option linter.all false
set_option Elab.async false

section
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

theorem JetData.reduced [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 96 ≤ s) (hv : 96 ≤ v₀) (hs' : s ≤ 420)
    (hu : Law U 3 b₀ w₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(w₀-3)+1 ≤ v₀) (hws : 33*v₀ ≤ 20*s+19)
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 209) (hw' : w₀ ≤ 90) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 7652 ∧ WeightCap Fin.val 3284 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 (6104500000/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117790 := by have := hr.tight;omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.costs (l:=l) hc hmax hr.joint_price
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(50000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur := ((hj.curve hu hi (by omega : b₀<2130706433) he hb hw hr
    (by omega) (by omega)).restrict hP)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : 6104000000/(l:ℚ)^2 ≤ 6104500000/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 50000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh₀.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hbase
  let S₀ := W₀.filter (fun z => eval (j₀ z) (pderiv 3 R) ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  have hwt : 2*(a-3)+1 ≤ v₀ := by omega
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hend hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hh₁ : Heavy B₀ P S₀ j₀ s v₀ l C₀ 50000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
    hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (mem_filter.mp hz).2) hf hwt (hder.short hd' hU hu' (hu.ordinary.trans (by omega)))
    (hU.short hu' (hu.ordinary.trans (by omega))) hVk

end Pine71
end
end

section UnitArc020
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterOccupancy71 -/
section
/-! Occupancy is nonincreasing and convex in the width of the new equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

open Census

def terms (a w c : ℕ) := ∑ g ∈ range (w/3+1),
  ∑ k ∈ range ((w-3*g)/2+1), ∑ j ∈ range (w-3*g-2*k+1),
    (a+1-(c+(1*g+k+j)))

theorem debit_eq (a w c d : ℕ) :
    debit a w c d = if d ≤ w then terms a (w-d) c else 0 := by
  unfold debit terms
  by_cases hd : d ≤ w
  · rw [if_pos hd]
    by_cases hc : c ≤ a
    · rw [if_pos ⟨hc,hd⟩,count_raw (standardS flat_standard) (standardT flat_standard)
        (show 0 < 3 by decide)]
      unfold raw
      refine sum_congr rfl fun g _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      omega
    rw [if_neg (by simp [hc])]
    symm
    refine sum_eq_zero fun g _ => sum_eq_zero fun k _ => sum_eq_zero fun j _ => ?_
    omega
  simp [hd]

theorem debit_width {c c' : ℕ} (h : c ≤ c') (a w d : ℕ) :
    debit a w c' d ≤ debit a w c d := by
  rw [debit_eq,debit_eq]
  split_ifs
  · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => Nat.sub_le_sub_left (Nat.add_le_add_right h _) _
  exact le_rfl

theorem occupancy_width {b b' : ℕ} (h : b ≤ b') (a w u r t z N : ℕ) :
    occupancy a w b' u r t z N ≤ occupancy a w b u r t z N :=
  sum_le_sum fun j _ => debit_width (Nat.add_le_add_left (Nat.mul_le_mul_left (j+1) h) _) _ _ _

theorem sub_blend {c l v : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hb : (c:ℚ) = p*l+q*v) (a : ℕ) :
    ((a-c:ℕ):ℚ) ≤ p*((a-l:ℕ):ℚ)+q*((a-v:ℕ):ℚ) := by
  by_cases h : c ≤ a
  · rw [Nat.cast_sub h,hb]
    have h₁ : (a:ℚ) ≤ l+((a-l:ℕ):ℚ) := by
      exact_mod_cast (show a ≤ l+(a-l) by omega)
    have h₂ : (a:ℚ) ≤ v+((a-v:ℕ):ℚ) := by
      exact_mod_cast (show a ≤ v+(a-v) by omega)
    linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hq,
      congrArg (fun y => y*(a:ℚ)) hs]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
  positivity

theorem debit_blend {c l v : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hb : (c:ℚ) = p*l+q*v) (a w d : ℕ) :
    (debit a w c d:ℚ) ≤ p*debit a w l d+q*debit a w v d := by
  rw [debit_eq,debit_eq,debit_eq]
  split_ifs
  · unfold terms
    simp only [Nat.cast_sum]
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _ => sub_blend hp hq hs ?_ _
    simp only [Nat.cast_add,hb,Nat.cast_mul,Nat.cast_one,one_mul]
    linarith only [congrArg (fun y => y*((g:ℚ)+k+j)) hs]
  simp

theorem occupancy_blend {b l v : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hb : (b:ℚ) = p*l+q*v) (a w u r t z N : ℕ) :
    (occupancy a w b u r t z N:ℚ) ≤
      p*occupancy a w l u r t z N+q*occupancy a w v u r t z N := by
  unfold occupancy roomAt
  simp only [Nat.cast_sum]
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => debit_blend hp hq hs ?_ _ _ _
  simp only [Nat.cast_add,Nat.cast_mul,hb]
  linarith only [congrArg (fun y => y*((j+1-z:ℕ):ℚ)*r) hs]

end Pine71.Layers
end
end

/- AsterRateBlend71 -/
section
/-! The normalized costs depend affinely on the jet degree and the slope. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {v l : ℕ} {p₀ q₀ s s₁ s₂ h k h₁ h₂ k₁ k₂ : ℚ}
variable (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
  (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂)

theorem blend_pos (hh : 0 < h₁) (hg : 0 < h₂)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (eh : h = p₀*h₁+q₀*h₂) : 0 < h := by
  rw [eh]
  rcases hp.eq_or_lt with h₀|h₀
  · subst p₀
    simp only [zero_add] at hs
    simpa [hs] using hg
  positivity

theorem blend_le (h₀ : h₁ ≤ k₁) (h₃ : h₂ ≤ k₂)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀)
    (eh : h = p₀*h₁+q₀*h₂) (ek : k = p₀*k₁+q₀*k₂) : h ≤ k := by
  rw [eh,ek]
  exact add_le_add (mul_le_mul_of_nonneg_left h₀ hp) (mul_le_mul_of_nonneg_left h₃ hq)

include hs in
theorem blend_const (a : ℚ) : a = p₀*a+q₀*a := by rw [←add_mul,hs,one_mul]

include hs hb he

theorem costH_blend (u : ℕ) :
    costH b u s = p₀*costH l u s₁+q₀*costH v u s₂ := by
  unfold costH
  rw [hb,he]
  linear_combination -220*(u:ℚ)*(vRate u:ℚ)^3*hs.symm

theorem costM_blend (u a w : ℕ) :
    costM b u s a w = p₀*costM l u s₁ a w+q₀*costM v u s₂ a w := by
  unfold costM
  rw [hb,he]
  linear_combination 20*(vRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem self_blend (u : ℕ) :
    costM b u s b u = p₀*costM l u s₁ l u+q₀*costM v u s₂ v u := by
  unfold costM
  rw [hb,he]
  linear_combination -220*(u:ℚ)^2*(vRate u:ℚ)^2*hs.symm

theorem center_blend (u a w r t z : ℕ) (ε : ℚ) :
    costM b u s (a+3) (w+3) + ε + z*costM b u s r t =
      p₀*(costM l u s₁ (a+3) (w+3) + ε + z*costM l u s₁ r t)+
      q₀*(costM v u s₂ (a+3) (w+3) + ε + z*costM v u s₂ r t) := by
  rw [costM_blend hs hb he,costM_blend hs hb he]
  linear_combination ε*hs.symm

end Pine71.Layers
end
end

/- AsterGate71 -/
section
/-! Every intermediate test follows from the two endpoint tests and the common error tolerance. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {p₀ q₀ s s₁ s₂ κ ε τ f σ : ℚ} {l v : ℕ}

variable {L₀ : ℕ}

structure Gate (a w b u r t z n m L₀ : ℕ) (s f κ ε τ σ : ℚ) : Prop where
  first : 33*(vRate u:ℚ) ≤ s
  second : 40*(b:ℚ) ≤ s+40
  pos : 0 < costH b u s
  cap : costM b u s b u ≤ κ
  horizontal : ((a+3:ℕ):ℚ)*20 ≤ τ*s
  vertical : ((w+3:ℕ):ℚ) ≤ τ*vRate u
  margin : 117790*costM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6) ≤ ε^2*f
  valid : Valid (costH b u s) (costM b u s b u) (costM b u s r t)
    (costM b u s (a+3) (w+3) + ε + z*costM b u s r t) (density f n)
    (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
  size : a ≤ 144500

namespace Gate

theorem blend (h₁ : Gate a w l u r t z n m L₀ s₁ f κ ε τ σ)
    (h₂ : Gate a w v u r t z n m L₀ s₂ f κ ε τ σ)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂) :
    Gate a w b u r t z n m L₀ s f κ ε τ σ := by
  have hh := costH_blend hs hb he u
  have hk := self_blend hs hb he u
  have hm := costM_blend hs hb he u (a+3) (w+3)
  have h₀ := blend_pos h₁.pos h₂.pos hp hq hs hh
  refine ⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
    blend_le h₁.second h₂.second hp hq ?_ ?_,h₀,
    blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
    blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
    blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
    Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
      (costM_blend hs hb he ..) (center_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
  · rw [hb];ring
  · rw [he];linarith only [hs]
  · rw [he];ring
  rw [hm];ring

variable (h : Gate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 275)
    (hl : 1 ≤ l) (hl' : l ≤ 275) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, Gauge B b u l s := by
  apply gauge hu hb h.first _ hl hl' he
  rcases b with _|b
  · simp only [Nat.zero_sub,Nat.cast_zero,mul_zero]
    exact le_trans (by positivity) h.first
  have hh := h.second
  rw [Nat.add_sub_cancel]
  push_cast at hh
  linarith only [hh]

theorem fit (hg : Gauge B b u l s) (ht : 0 ≤ τ) (hε : 0 < ε) :
    Margin B b u l a w n f κ ε := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨hε,τ,ht,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have h₁ := mul_le_mul_of_nonneg_left h.horizontal hl.le
    have h₂ := congrArg (fun x => τ*x) hg.hor
    linarith only [h₁,h₂]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    exact h.vertical
  rw [hg.mixed_eq]
  exact h.margin

end Gate

end Pine71.Layers
end
end

/- AsterLicense71 -/
section
/-! The common-denominator interpolation for points of an integral interval. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l v : ℕ}

def Licensed (a w b u r t z n : ℕ) (f σ : ℚ) : Prop :=
  ∃ (B : Box Coord) (l m L₀ : ℕ) (s κ ε τ : ℚ),
    b ≤ m ∧ 0 < L₀ ∧ L₀ ≤ b ∧ 0 < ε ∧ 0 ≤ τ ∧ Gauge B b u l s ∧ Gate a w b u r t z n m L₀ s f κ ε τ σ

theorem bracket {s₁ s₂ : ℕ} (hl : l ≤ b) (hv : b ≤ v) (hc : v ≤ 275) :
    ∃ (p q : ℚ) (i j : ℕ),0 ≤ p ∧ 0 ≤ q ∧ p+q=1 ∧ (b:ℚ)=p*l+q*v ∧
      1 ≤ i ∧ i ≤ 275 ∧ i*(p*s₁+q*s₂) = (j:ℚ) := by
  rcases lt_or_eq_of_le (hl.trans hv) with ht|ht
  · have h₀ : (0:ℚ) < (v:ℚ)-l := sub_pos.mpr (by exact_mod_cast ht)
    have h₁ : (l:ℚ) ≤ b := by exact_mod_cast hl
    have h₂ : (b:ℚ) ≤ v := by exact_mod_cast hv
    refine ⟨((v:ℚ)-b)/(v-l),((b:ℚ)-l)/(v-l),v-l,(v-b)*s₁+(b-l)*s₂,
      div_nonneg (sub_nonneg.mpr h₂) h₀.le,div_nonneg (sub_nonneg.mpr h₁) h₀.le,
      ?_,?_,by omega,by omega,?_⟩
    · field_simp
      ring
    · field_simp
      ring
    rw [Nat.cast_sub ht.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv,
      Nat.cast_sub hl]
    field_simp
  have he : b=l := by omega
  exact ⟨1,0,1,s₁,by decide,by decide,by norm_num,by simp [he],
    by decide,by decide,by simp⟩

theorem Licensed.between {s₁ s₂ : ℕ} (hl₀ : 0 < l)
    (h₁ : Gate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
    (h₂ : Gate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hu : 3 ≤ u) (hc : v ≤ 275) (hl : l ≤ b) (hv : b ≤ v) :
    Licensed a w b u r t z n f σ := by
  obtain ⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩ := bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
  have hh := Gate.blend h₁ h₂ hp hq hs hb rfl
  obtain ⟨B,l,hg⟩ := hh.gauge_for hu (hv.trans hc) hi hi' he
  exact ⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

theorem origin_gauge (hu : 3 ≤ u) (hb : b ≤ 275) :
    ∃ B : Box Coord,∃ l,Gauge B b u l (originRate b u) := by
  have h₁ : 33*vRate u ≤ originRate b u := le_max_left ..
  have h₂ : 40*(b-1) ≤ originRate b u := le_max_right ..
  exact gauge (l:=1) hu hb (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    (by decide) (by decide) (j:=originRate b u) (by simp)

end Pine71.Layers
end
end

/- AsterDeny71 -/
section
/-! Application of a licensed numerical interval to the full unaided layer bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l : ℕ} {P : ℕ → MvPolynomial Coord E → Prop}
  [Infinite E]

theorem Gate.deny {L₀ : ℕ} (h : Gate a w b u r t z n m L₀ s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m) (hl₀ : 0 < L₀) (hb₀ : L₀ ≤ b)
    (hg : Gauge B b u l s)
    (ht : Tested B H b u l S y e f κ)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0) : False := by
  subst n
  have h₀ : 0 < strength B l b u := hg.volume_eq.symm ▸ h.pos
  have h₁ := hh.account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
  have h₂ := h.valid S e hS' (fun x hx =>
    ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
      have hd := ht.model.degree
      rw [hg.first,one_weight] at hd
      exact hd.le) hm)⟩) ht.budget
  simp only [center,hg.volume_eq,hg.mixed_eq] at h₁
  exact h₂.not_ge h₁

theorem Licensed.deny (h : Licensed a w b u r t z n f σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < f)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ}, Band B H b u (sRate b u) (vRate u) l →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (f/(l:ℚ)^2) (117790/(l:ℚ))) : False := by
  obtain ⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc (hg.band hH hi) e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Pine71.Layers
end
end

/- AsterShortPartial71 -/
section
/-! Take an ordinary partial directly on the undivided auxiliary equation. This preserves contact on singular as well as regular samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {k : Type} [Field k] [Algebra (Polynomial k) E]
  {R : MvPolynomial Coord (Polynomial k)} {p : ℕ}

theorem sheet_partial (h : Sheet Fin.val n m R) :
    Sheet Fin.val n m (pderiv 3 R) := by
  have hs (x) (hx : x ∈ (pderiv 3 R).support) :
      x+Finsupp.single 3 1 ∈ R.support := by
    rw [MvPolynomial.mem_support_iff,coeff_pderiv] at hx
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hx)
  constructor
  · intro x hx
    have hd := h.1 _ (hs _ hx)
    rw [map_add Finsupp.degree,Finsupp.degree_single] at hd
    rw [coeff_pderiv,←Nat.cast_one (R:=Polynomial k),←Nat.cast_add]
    exact Nat.add_le_add_right Polynomial.natDegree_mul_le _ |>.trans (by
      rw [Polynomial.natDegree_natCast];omega)
  intro x hx
  have h₂ := h.2 _ (hs _ hx)
  rw [map_add,map_add,Finsupp.degree_single] at h₂
  omega

theorem short_partial (h : ShortEq k F) : ShortEq k (pderiv 3 F) := by
  obtain ⟨R,n,m,hs,hn,rfl⟩ := h
  exact ⟨_,n,m,sheet_partial hs,hn,pderiv_map⟩

theorem drop_power [CharP E p] (h : Prime H) (hd : pderiv 3 H ≠ 0)
    (hj : 0 < j) (hp : j < p)
    (hF : ¬H^(j+1) ∣ F) (hj' : H^j ∣ F) :
    ¬ H^j ∣ pderiv 3 F := by
  obtain ⟨G,rfl⟩ := hj'
  have hG : ¬H ∣ G := by
    intro h₀
    exact hF (by rw [pow_succ];exact mul_dvd_mul_left _ h₀)
  have h₀ : (j:E) ≠ 0 :=
    fun hz => Nat.not_dvd_of_pos_of_lt hj hp ((CharP.cast_eq_zero_iff E p j).mp hz)
  have h₁ : ¬ H ∣ (j:MvPolynomial Coord E) := by
    intro he
    have hu : IsUnit (j:MvPolynomial Coord E) := by
      rw [←map_natCast (MvPolynomial.C (σ:=Coord) (R:=E))]
      exact (isUnit_iff_ne_zero.mpr h₀).map _
    exact h.not_isUnit (isUnit_of_dvd_unit he hu)
  intro hx
  rw [pderiv_mul,pderiv_pow] at hx
  have hy := (dvd_add_left (dvd_mul_right (H^j) (pderiv 3 G))).mp hx
  have hz : H^(j-1)*H ∣ H^(j-1)*((j:MvPolynomial Coord E)*pderiv 3 H*G) := by
    rw [←pow_succ,Nat.sub_add_cancel hj]
    convert hy using 1
    ring
  have hw := (mul_dvd_mul_iff_left (pow_ne_zero (j-1) h.ne_zero)).mp hz
  have hs := (h.dvd_or_dvd ((h.dvd_or_dvd hw).resolve_right hG)).resolve_left h₁
  exact partial_out hd (Ideal.mem_span_singleton.mpr hs)

end Pine71.Layers
end
end

/- AsterAuxiliary71 -/
section
/-! The smaller interpolation scale produces an independent physical equation of degree at most 7619. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {k : Type} [Field k] [Algebra (Polynomial k) E]
  [CharP E 2130706433] {σ : ℚ}

def brief (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a j : ℕ) (F : MvPolynomial Coord E) :=
  F.totalDegree ≤ a ∧ WeightCap Fin.val 3284 F ∧ ShortEq k F ∧ ∀ x ∈ T,F ∈ thick (y x) j

def aux (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a : ℕ) (H : MvPolynomial Coord E) :=
  ∃ F,F ∉ Ideal.span {H} ∧ F.totalDegree ≤ a ∧ WeightCap Fin.val 3284 F ∧ ShortEq k F ∧ ∀ x ∈ T,eval (y x) F = 0

theorem brief.lower (h : brief k T y a (j+1) F) : brief k T y a j F :=
  ⟨h.1,h.2.1,h.2.2.1,fun x hx => thick_anti _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩

theorem brief.diff (h : brief k T y a (j+1) F) : brief k T y a j (pderiv 3 F) := by
  refine ⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),short_partial h.2.2.1,fun x hx => partial_thick 3 (h.2.2.2 x hx)⟩
  exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))

theorem brief.extract (h : brief k T y a (j+1) F) (hh : Prime H)
    (hd : pderiv 3 H ≠ 0) (hj : j < 2130706433) (hf : ¬H^(j+1) ∣ F) :
    aux k T y a H := by
  induction j generalizing F with
  | zero =>
    rw [zero_add,pow_one] at hf
    refine ⟨F,fun he => hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx => ?_⟩
    rw [←aeval_eq_eval,←thick_one]
    exact h.2.2.2 x hx
  | succ j ih =>
    by_cases hn : H^(j+1) ∣ F
    · exact ih h.diff (by omega) (drop_power hh hd (by omega) hj hf hn)
    exact ih h.lower (by omega) hn

theorem Supply.auxiliary (h : Supply T y a w a (brief k T y a) σ)
    (hp : Prior D T y a w r t z) (hH : TypeCap H b u) (hd : pderiv 3 H ≠ 0)
    (hc : IsRelPrime D H) (ha : a ≤ 2130706433)
    (hs : (occupancy a w b u r t z a:ℚ) < σ) :
    aux k T y a H := by
  obtain ⟨j,hj,F,hF,hn⟩ := h.extra hp hH hc hs
  exact hF.extract hH.prime hd (hj.trans_le ha) hn

theorem aux.subset (h : aux k T y a H) (hS : S ⊆ T) :
    aux k S y a H := by
  obtain ⟨F,hF,h₁,h₂,h₂',h₃⟩ := h
  exact ⟨F,hF,h₁,h₂,h₂',fun x hx => h₃ x (hS hx)⟩

end Pine71.Layers
end
end

/- AsterLowerCount71 -/
section
/-! A single upper bound for both projected indices, with
room to charge the worst allowed first degree in the test. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Census
open MvPolynomial
variable {b₀ u₀ : ℕ} {w₀ : K → ℕ} {a₀ : ℚ}
  [CharP E 2130706433]

def projectedCost (b u : ℚ) (s v : ℕ) :=
  (planeFee s v:ℚ)*((2*b-u)*(v:ℚ)^2+2*u*v*(2*(s:ℚ)-v))/4

theorem TypeCap.lower_count
    (hc : TypeCap R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n) (h₀ : ShortEq k R)
    (ht : T.Nonempty) (he : ∀ z ∈ T,eval (j₀ z) R = 0)
    (hu : 0 < u₀) (h3 : 3 ∉ R.vars)
    (hb : b₀ ≤ y) (hdeg : y ≤ 275) (hs : 2*(y-1) ≤ s)
    (hv : 2*u₀-1 ≤ v₀) (hw : v₀ < s) :
    (T.card:ℚ) ≤ projectedCost y u₀ s v₀ := by
  obtain ⟨i,hi,ha⟩ := hc.active_last
  have hi' := hc.variable_pos hu ha
  have hne : i ≠ 3 := by rintro rfl;exact h3 hi
  have h₃ : i < 3 := by fin_cases i <;> first | decide | contradiction
  let B₀ := scalarBox (6*s) v₀ (by omega) (by omega)
  have hR : Room B₀ := ⟨standard _ _,show 6*v₀ < 6*s by omega,dvd_mul_right _ _⟩
  have hsp : Speeds B₀ 6 s v₀ :=
    ⟨hR.first,hR.second,by decide,by omega,by omega,le_rfl,le_rfl⟩
  have hl := (hc.model hR).thin hj hr hd h₀ hi ha h₃ ht he hsp (by omega) (by omega) (by omega)
  refine hl.trans ?_
  change ((planeFee s v₀:ℚ)/(6:ℚ)^2) * mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 3 ≤ _
  unfold mixed projectedCost
  push_cast
  have hb' : (b₀:ℚ) ≤ y := by exact_mod_cast hb
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ))) (Nat.cast_nonneg (planeFee s v₀) : (0:ℚ) ≤ _)]

end Census
end Pine71
end
end

/- AsterSetup71 -/
section
/-! The general setup works after extension of scalars. The physical setup retains both scales and the constant subfield. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

def longSum : ℚ := 36882795867559211072071774/46213
def shortSum : ℚ := 13766672592932805280/46213

structure Setup (f : Family) (y : K → Coord → E) where
  basis : f.Basis
  rate : Rate
  rates : rate.Valid basis.d
  ι : K →+* E
  base : E
  d : Derivation ℤ E E
  jets : JetData f ι base d y f.labels 3 2130706433
  supply : Supply f.labels y 144500 63000 144500 (fun _ _ => True) longSum

structure Concrete (k : Type) [Field k] [Algebra (Polynomial k) E]
    (f : Family) (y : K → Coord → E) extends Setup f y where
  base_eq : base = algebraMap (Polynomial k) E Polynomial.X
  properties : PhysicalBase k d ι 2130706433
  fromFamily : CharP k 2130706433 ∧ ∃ ρ : K →+* k,
    (∀ z∈f.labels, (f.g z).natDegree ≤ 132102) ∧
    y = fun z i => algebraMap (Polynomial k) E
      (let P := (f.g z).map ρ
       ![P,Polynomial.derivative P,Polynomial.derivative (Polynomial.derivative P),
         Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P))] i)
  supply' : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) shortSum

structure Incidence (f : Family) (y : K → Coord → E)
    (H : MvPolynomial Coord E) (b u : ℕ) (S : Finset K) : Prop extends TypeCap H b u where
  inside : S ⊆ f.labels
  nonempty : S.Nonempty
  vanishes : ∀ z ∈ S,eval (y z) H = 0

structure Full (f : Family) (y : K → Coord → E)
    (H : MvPolynomial Coord E) (b u : ℕ) (S : Finset K) : Prop
    extends Incidence f y H b u S where
  active : 3 ∈ H.vars
  small : b ≤ 275

theorem Incidence.restrict (h : Incidence f y H b u T) (hS : S ⊆ T) (hne : S.Nonempty) :
    Incidence f y H b u S :=
  ⟨h.toTypeCap,hS.trans h.inside,hne,fun z hz => h.vanishes z (hS hz)⟩

theorem Concrete.jets_at (g : Concrete k f y) (hS : S ⊆ f.labels) :
    JetData f g.ι (ν Polynomial.X) g.d y S 3 2130706433 := by
  rw [←g.base_eq]
  exact g.jets.sub hS le_rfl

theorem Incidence.projected (h : Incidence f y H b u T) (g : Concrete k f y)
    (hpoly : PolyBox k q H) (hq : q ≤ 1100000000)
    (hu : 0 < u) (h₀ : 3 ∉ H.vars) (hb : b ≤ m) (hm : m ≤ 275)
    (hw : 2*u-1 < 2*(m-1)) :
    (T.card:ℚ) ≤ projectedCost m u (↑(2*(m-1):ℕ)) (↑(2*u-1:ℕ)) :=
  h.toTypeCap.lower_count (g.jets_at h.inside) g.rates g.properties
    (hpoly.short hq (h.degree.le.trans (hb.trans hm)))
    h.nonempty h.vanishes hu h₀ hb hm le_rfl le_rfl hw

namespace Full
variable (h : Full f y H b u T)
include h

theorem restrict (hS : S ⊆ T) (hne : S.Nonempty) : Full f y H b u S :=
  ⟨h.toIncidence.restrict hS hne,h.active,h.small⟩

theorem low : 3 ≤ u := h.mem_index h.active

theorem derivative : pderiv 3 H ≠ 0 :=
  active_partial (h.degree.le.trans_lt (h.small.trans_lt (by decide : 275 < 2130706433))) h.active

theorem unit (g : Setup f y) (hg : Gauge B b u l s) :
    B.Scene H T y (fun _ => 1) (117790^2/(l:ℚ)^2) (117790/(l:ℚ)) :=
  (hg.band h.toTypeCap h.active).unit g.rates (by decide)
    (g.jets.sub h.inside le_rfl) h.vanishes h.nonempty

end Full
end Pine71.Layers
end
end

/- AsterCuts71 -/
section
/-! Uniform cut, mandatory power, and graph estimates in the original slope. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

def slice (b u a w : ℕ) : ℚ :=
  (117790^2/720)*costM b u (originRate b u) a w

def discard (b u : ℕ) : ℚ := slice b u b u

theorem Gauge.convert (h : Gauge B b u l (originRate b u)) (a w : ℕ) :
    (117790^2/(l:ℚ)^2)*mixed B.a B.b b u a w = slice b u a w := by
  rw [slice,←h.mixed_eq,←renormalize h.speed.pos]
  ring

theorem slice_pos (hu : 3 ≤ u) (hb : b ≤ 275) (a w : ℕ) : 0 ≤ slice b u a w := by
  obtain ⟨B,l,hg⟩ := origin_gauge hu hb
  rw [slice,←hg.mixed_eq]
  exact mul_nonneg (by positivity) (charge_nonneg hg.toRoom ..)

namespace Full
variable (h : Full f y H b u T)
include h

theorem singular (g : Setup f y) :
    ((T.filter (fun z => eval (y z) (pderiv 3 H) = 0)).card:ℚ) ≤ discard b u := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  exact ((h.model hg.toRoom).derivative_bound (h.unit g hg) h.derivative).trans_eq
    (hg.convert ..)

theorem intersection (g : Setup f y) (hG : G ∈ flat.frame E a w) (hn : ¬H ∣ G)
    (hh : ∀ z ∈ T,eval (y z) G = 0) :
    (T.card:ℚ) ≤ slice b u a w := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [←cap_eq hg.toStandard] at hG
  have he := (h.model hg.toRoom).portion_bound (h.unit g hg)
    (fun h' => hn (Ideal.mem_span_singleton.mp h')) hG
  rw [filter_true_of_mem hh,hg.convert] at he
  exact he

theorem prior (g : Setup f y)
    (hh : slice b u a w < ((z:ℚ)+1)*((T.card:ℚ)-discard b u)) :
    Prior H f.labels y a w b u z := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  apply Prior.of_model (h.model hg.toRoom) (h.unit g hg) h.derivative h.inside
  rw [hg.convert,hg.convert]
  exact hh

theorem graph_count (g : Concrete k f y) (hF : ShortEq k H) (hu : u = v+2)
    (hs : m ≤ 18) (hv : 0 < v) (hv' : v ≤ 3) (hy : b ≤ m+1) (hw : v ≤ m)
    (h₁ : firstCost m v ≤ A)
    (h₂ : pderiv 2 (pderiv 3 H) ≠ 0 → 3 ≤ v → secondCost m v ≤ A) :
    (T.card:ℚ) ≤ 568400000000000*A + discard b u := by
  subst u
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [discard,←hg.convert]
  exact (h.model hg.toRoom).graph_count g.properties (g.jets_at h.inside)
    g.rates (h.unit g.toSetup hg) hs hv hv' hy hw h.derivative hF h₁ h₂

end Full
end Pine71.Layers
end
end

/- AsterAfford71 -/
section
/-! Connection from checked width intervals to the actual size of a factor, using either one or two physical scales. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

def Plain (b u r t z n : ℕ) :=
  Licensed 144500 63000 b u r t z n (117790^2) longSum

def tierFee (y u : ℕ) : ℕ :=
  if y ≤ 248 ∧ 15 ≤ u ∧ u ≤ 107 then max (Trace.price (vRate u)) 6102549800 else 7718000000

theorem tier_pos (y u : ℕ) : 0 < (tierFee y u:ℚ) := by
  unfold tierFee
  split
  · unfold Trace.price Trace.buffer
    positivity
  norm_num

def Supplemental (b u r t z n : ℕ) : Prop :=
  ∀ {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
    {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    {f : Family} {T : Finset K} {y : K → Coord → E}
    {H D : MvPolynomial Coord E} {m : ℕ},
    Full f y H b u T → Concrete k f y → Prior D f.labels y 144500 63000 r t z →
      (∀ x ∈ T,eval (y x) D ≠ 0) → Accessible (Ideal.span {H}) → PolyBox k m H →
      m ≤ 1100000000 → 0 < n → T.card < n

def Afford (b u r t z n : ℕ) :=
  Supplemental b u r t z n ∨ Plain b u r t z n ∨
    ((occupancy 7619 3284 b u r t z 7619:ℚ) < shortSum ∧
      ∃ y, b ≤ y ∧ Licensed 144500 63000 b u r t z n (tierFee y u) longSum)

theorem Incidence.coprime (h : Incidence f y H b u T)
    (hd : ∀ z ∈ T,eval (y z) D ≠ 0) : IsRelPrime D H := by
  apply IsRelPrime.symm
  apply h.prime.irreducible.isRelPrime_iff_not_dvd.mpr
  rintro ⟨G,rfl⟩
  obtain ⟨z,hz⟩ := h.nonempty
  exact hd z hz (by rw [map_mul,h.vanishes z hz,zero_mul])

namespace Full
variable (h : Full f y H b u T)
include h

theorem plain (g : Setup f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (h₀ : 0 < n)
    (he : Plain b u r t z n) : T.card < n := by
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets.sub (hS.trans h.inside) (le_refl (3 : Coord))
  exact hb.scene g.rates (by decide) hj ho hw (by positivity)
    (hb.ordinary g.rates (by decide) hj)

theorem afford (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (he : Afford b u r t z n) :
    T.card < n := by
  rcases he with he|he|⟨hs₀,y₁,hy₁,he⟩
  · exact he h g hp hd ha hR hm h₀
  · exact h.plain g.toSetup hp hd ha h₀ he
  have hx := g.supply'.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (tier_pos y₁ u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨F,hF,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)
  refine hb.scene g.rates (by decide) hj ho hw (tier_pos y₁ u).le ?_
  unfold tierFee
  split
  · rename_i hu
    obtain ⟨κ₀,hι⟩ := g.properties.inclusion
    have hn' := g.properties.length
    have hx' := g.rates.bounds.2.2.1
    have hs' := hb.small
    refine (hj.wide_reduced (cut:=false) hb.speed hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
      (hb.speed.vertical.trans hb.room.flat.le)
      (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
      hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;omega) hb.active (hy₁.trans hu.1) hu.2.2 hb.prime hR hm
      ⟨F,hF,hdeg.trans (by decide),hfw,(by simp),hsf,hv⟩).mono ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Trace.fresh_le _ _).trans (le_max_left _ _))) (by positivity)
  exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans (by decide),hsf,hv⟩

end Full
end Pine71.Layers
end
end

/- AsterPaired71 -/
section
/-! The two degrees of a foreign prime together cost at most half of the original pair. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

theorem mapped_degree (ι : E →+* L) (H : MvPolynomial Coord E) :
    (MvPolynomial.map ι H).totalDegree = H.totalDegree := by
  rw [totalDegree,totalDegree,support_map_of_injective _ ι.injective]

theorem mapped_index (ι : E →+* L) (H : MvPolynomial Coord E) :
    idx (MvPolynomial.map ι H) = idx H := by
  unfold idx weightedTotalDegree
  rw [support_map_of_injective _ ι.injective]

theorem paired (h : TypeCap H b u) (hp : TypeCap P n m)
    (hd : P ∣ ρ H) (hn : ¬Prime (ρ H)) :
    2*n ≤ b ∧ 2*m ≤ u ∧
      ∃ Q : MvPolynomial Coord L,TypeCap Q n m ∧ Q ∣ ρ H ∧ ¬P ∣ Q := by
  obtain ⟨g,hg⟩ := moved h.prime hp.prime hd hn
  have hq : Prime (twist g P) := (MulEquiv.prime_iff _).mpr hp.prime
  have ht : TypeCap (twist g P) n m := ⟨hq,
    (mapped_degree g.toRingEquiv.toRingHom P).trans hp.degree,
    (mapped_index g.toRingEquiv.toRingHom P).trans hp.index⟩
  have h₀ := Covers.base hd g
  have hc := hp.prime.irreducible.isRelPrime_iff_not_dvd.mpr hg
  have hr := hc.mul_dvd hd h₀
  obtain ⟨W,hw⟩ := hr
  have hl := (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    h.prime.ne_zero
  have hw' : W ≠ 0 := right_ne_zero_of_mul (hw ▸ hl)
  have hp' := mul_ne_zero hp.prime.ne_zero hq.ne_zero
  have h₁ := (mapped_degree (algebraMap E L) H).trans h.degree
  have h₂ := (mapped_index (algebraMap E L) H).trans h.index
  rw [hw,totalDegree_mul_of_isDomain hp' hw',
    totalDegree_mul_of_isDomain hp.prime.ne_zero hq.ne_zero,hp.degree,ht.degree] at h₁
  rw [hw,idx,weight_mul _ hp' hw',weight_mul _ hp.prime.ne_zero hq.ne_zero,
    ←idx,←idx,hp.index,ht.index] at h₂
  exact ⟨by omega,by omega,_,ht,h₀,hg⟩

theorem first_factor (h : TypeCap H b u) :
    ∃ P : MvPolynomial Coord L,Prime P ∧ P ∣ ρ H := by
  have hn := (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    h.prime.ne_zero
  have hu : ¬IsUnit (ρ H) := by
    intro hu
    exact h.degree_pos.ne' <| ((mapped_degree (algebraMap E L) H).trans h.degree).symm.trans
      (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  obtain ⟨Q,hQ,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hn
  exact ⟨Q,UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ,hd⟩

end Pine71.Factors
end
end

/- AsterExtendJets71 -/
section
/-! Extend the diagonal sample jets through a separable algebraic extension using the existing formally smooth lifting lemma. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Koala73.Protocol Layers

variable {f : Family} {y : K → Coord → E} {T : Finset K}
  {ι : K →+* E} {w : E} {d : Derivation ℤ E E}

def extended (L : Type) [Field L] [Algebra E L] (y : K → Coord → E) :=
  fun z => extPoint L (y z)

variable (L) in
theorem extend_jets (h : JetData f ι w d y T 3 n) :
    ∃ D : Derivation ℤ L L,JetData f ((algebraMap E L).comp ι)
      (algebraMap E L w) D (extended L y) T 3 n := by
  have := Algebra.FormallyEtale.of_isSeparable E L
  obtain ⟨D,hD⟩ := Koala73.Polar.prolong L d
  let j := algebraMap E L
  refine ⟨D,fun c => ?_,?_,fun i hi => ?_,fun a => ?_,h.inside,?_,fun z hz => ?_,
    fun z hz i hi => ?_⟩
  · rw [RingHom.comp_apply,hD,h.constant,map_zero]
  · rw [hD,h.unit,map_one]
  · simpa only [map_add,map_natCast,map_one] using
      ((map_ne_zero_iff j j.injective).mpr (h.char i hi))
  · simpa only [nodeAt,RingHom.comp_apply,map_sub] using
      ((map_ne_zero_iff j j.injective).mpr (h.fresh a))
  · intro x hx z hz he
    exact h.values hx hz (j.injective he)
  · change algebraMap E L (y z 0) = _
    rw [h.init z hz,translate,translate,←Polynomial.coeff_map,Polynomial.map_taylor,
      Polynomial.map_map]
  change D (algebraMap E L (y z i)) = algebraMap E L (y z _)
  rw [hD,h.aligned z hz i hi]

end Pine71.Factors
end
end

/- AsterLiftSupply71 -/
section
/-! All ambient contact orders and the sum of ranks survive extension of the coefficient field. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Koala73.Protocol Layers Module

variable {f : Family} {y : K → Coord → E} {T : Finset K}
  {V : Submodule E (MvPolynomial Coord E)} {j w : ℕ}

theorem map_around (x : Coord → E) (H : MvPolynomial Coord E) :
    around (extPoint L x) (ρ H) = ρ (around x H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [around]
  | add H F ih ih' => rw [map_add,map_add,ih,ih',map_add,map_add]
  | mul_X H i ih => rw [map_mul,map_mul,ih,map_mul,map_mul];simp [around,extPoint]

theorem map_contact (h : H ∈ thick x j) : ρ H ∈ thick (extPoint L x) j := by
  refine in_thick.mpr fun i hi => ?_
  rw [map_around,coeff_map,in_thick.mp h i hi,map_zero]

def liftSpace (L : Type) [Field L] [Algebra E L] (V : Submodule E (MvPolynomial Coord E)) :=
  Submodule.span L (MvPolynomial.map (algebraMap E L) '' (V : Set (MvPolynomial Coord E)))

theorem lift_stage (h : Stage T y b w j V) :
    Stage T (extended L y) b w j (liftSpace L V) := by
  refine ⟨Submodule.span_le.mpr ?_,fun F hF z hz => ?_⟩
  · rintro _ ⟨G,hG,rfl⟩
    exact Extension.frame _ (h.cap hG)
  have he : liftSpace L V ≤ (thick (extended L y z) j).restrictScalars L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨G,hG,rfl⟩
    exact map_contact (h.contact _ hG z hz)
  exact he hF

theorem full_rank (V : Submodule E (MvPolynomial Coord E)) :
    Box.imageDim ⊥ V = finrank E V := by
  apply (Submodule.equivMapOfInjective _ _ _).finrank_eq.symm
  intro x y h
  exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_sub (Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial Coord E))) _ _).trans
      (sub_eq_zero.mpr h))))

theorem lift_rank (L : Type) [Field L] [Algebra E L] (h : Stage T y b w j V) :
    finrank E V ≤ finrank L (liftSpace L V) := by
  let _ := Submodule.finiteDimensional_of_le h.cap
  let _ := Submodule.finiteDimensional_of_le (lift_stage (L:=L) h).cap
  rw [←full_rank,←full_rank]
  exact Extension.rank bot_le (fun F hF => Submodule.subset_span ⟨_,hF,rfl⟩)

def long_lift (L : Type) [Field L] [Algebra E L] {σ : ℚ} (h : Supply T y b w n (fun _ _ => True) σ) :
    Supply T (extended L y) b w n (fun _ _ => True) σ where
  spaces j := liftSpace L (h.spaces j)
  proper j hj := lift_stage (h.proper j hj)
  rows _ _ := fun F _ => Submodule.subset_span (show True from trivial)
  lower := h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj =>
    lift_rank L (h.proper j (mem_range.mp hj))))

theorem setup_lift (L : Type) [Field L] [Algebra E L] [IsGalois E L] (g : Setup f y) :
    Nonempty (Setup f (extended L y)) := by
  obtain ⟨D,hD⟩ := extend_jets L g.jets
  exact ⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩

end Pine71.Factors
end
end

/- AsterLiftPrior71 -/
section
/-! The prescribed factors survive extension of scalars. Coefficientwise linear projections commute with translation and detect ideal membership. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Extension Layers Koala73.Protocol
variable {c : L} {ℓ : L →ₗ[E] E}
  {I : Ideal (MvPolynomial Coord E)} {r t z w j : ℕ}
  {y : K → Coord → E} {T : Finset K}

theorem project_C (ℓ : L →ₗ[E] E) (c : L) :
    project ℓ (MvPolynomial.C c) = MvPolynomial.C (ℓ c) := by
  ext a
  rw [project_coeff,coeff_C,coeff_C]
  split_ifs <;> simp

theorem project_shift (ℓ : L →ₗ[E] E) (x : Coord → E) (F : MvPolynomial Coord L) :
    project ℓ (around (extPoint L x) F) = around x (project ℓ F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [around,project_C]
  | add F G ih ih' => rw [map_add,map_add,ih,ih',map_add,map_add]
  | mul_X F i ih =>
    have he : MvPolynomial.X i = ρ (MvPolynomial.X i) := (map_X ..).symm
    rw [map_mul,he,project_mul,map_mul (around x),map_around,project_mul,ih]

theorem project_contact (h : F ∈ thick (extPoint L x) j) :
    project ℓ F ∈ thick x j := by
  refine in_thick.mpr fun i hi => ?_
  rw [←project_shift,project_coeff,in_thick.mp h i hi,map_zero]

theorem support_project (ℓ : L →ₗ[E] E) (F : MvPolynomial Coord L) :
    (project ℓ F).support ⊆ F.support := by
  intro i hi
  rw [mem_support_iff,project_coeff] at hi
  exact mem_support_iff.mpr (fun h => hi (by rw [h,map_zero]))

theorem projected (h : ∀ ℓ : L →ₗ[E] E,project ℓ F ∈ I) : F ∈ I.map ρ := by
  induction F using WellFounded.induction (measure (fun g : MvPolynomial Coord L =>
    g.support.card)).wf with
  | h F ih =>
    by_cases hF : F = 0
    · rw [hF];exact Ideal.zero_mem _
    obtain ⟨a,ha⟩ := support_nonempty.mpr hF
    obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one E (mem_support_iff.mp ha)
    let U := F.coeff a • ρ (project ℓ F)
    have hu : U ∈ I.map ρ :=
      ((I.map ρ).restrictScalars L).smul_mem (F.coeff a) (Ideal.mem_map_of_mem _ (h ℓ))
    have hs : (F-U).support ⊂ F.support := by
      constructor
      · intro i hi
        by_contra hn
        apply mem_support_iff.mp hi
        unfold U
        rw [coeff_sub,coeff_smul,coeff_map,project_coeff,
          notMem_support_iff.mp hn]
        simp
      intro he
      apply mem_support_iff.mp (he ha)
      unfold U
      rw [coeff_sub,coeff_smul,coeff_map,project_coeff,hℓ,map_one,smul_eq_mul,mul_one,sub_self]
    have hh : F-U ∈ I.map ρ := by
      refine ih _ (Finset.card_lt_card hs) ?_
      intro d
      unfold U
      rw [map_sub,project_smul]
      exact I.sub_mem (h d) ((I.restrictScalars E).smul_mem _ (h ℓ))
    exact (sub_add_cancel F U) ▸ (I.map ρ).add_mem hh hu

theorem lift_prior [IsGalois E L] (h : Prior D T y b w r t z) :
    Prior (ρ D) T (extended L y) b w r t z := by
  have hn := (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr h.ne
  refine ⟨hn,h.degree.trans_eq (mapped_degree _ _).symm,h.index.trans_eq
    (mapped_index _ _).symm,fun {j F} hF hc => ?_⟩
  rw [←map_pow,←Ideal.mem_span_singleton,←Set.image_singleton,←Ideal.map_span]
  apply projected
  intro ℓ
  apply Ideal.mem_span_singleton.mpr
  obtain ⟨h₁,h₂⟩ := flat.mem_frame.mp hF
  exact h.divides (flat.mem_frame.mpr
    ⟨h₁.via (support_project ℓ F),h₂.via (support_project ℓ F)⟩)
    (fun x hx => project_contact (hc x hx))

end Pine71.Factors
end
end

/- AsterForeign71 -/
section
/-! Transfer of the active partial and the two simultaneous equations for an irreducible factor over a separable closure. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Layers Koala73.Protocol
variable [Infinite E] [Infinite L] [IsSepClosed L] [CharP L 2130706433] [CharP E 2130706433]
  {f : Family} {y : K → Coord → E} {T : Finset K}

theorem active (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H)
    (hx : pderiv 3 H ≠ 0) : 3 ∈ P.vars := by
  have hm : pderiv 3 (ρ H) ≠ 0 := by
    rw [pderiv_map]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hx
  by_contra hn
  have hv := pderiv_eq_zero_of_notMem_vars hn
  apply partial_out hm
  apply Ideal.mem_span_singleton.mpr
  apply all_conjugates hH hp hd
  intro g
  obtain ⟨R,hr⟩ := Covers.base hd g
  have he : pderiv 3 (twist g P) = 0 := by
    rw [twist,mapEquiv_apply,pderiv_map,hv,map_zero]
  rw [hr,pderiv_mul,he,zero_mul,zero_add]
  exact dvd_mul_right ..

theorem accessible (hp : Prime P) (hd : pderiv 3 P ≠ 0) :
    Accessible (Ideal.span {P}) := by
  obtain ⟨x,hx⟩ := Projection.simple_point hp hd
  refine ⟨Ideal.isPrime_span_singleton_of_prime hp,⟨P,hp.ne_zero,rfl⟩,L,
    inferInstance,inferInstance,x,?_⟩
  rw [Ideal.map_span,Set.image_singleton]
  have he : MvPolynomial.map (algebraMap L L) P = P := by
    ext a
    rw [coeff_map]
    rfl
  rw [he]
  exact hx

theorem full (h : Full f y H b u T) (hp : TypeCap P n m) (hd : P ∣ ρ H)
    (hl : 2*n ≤ b) :
    Full f (extended L y) P n m T := by
  have h₀ := h.small
  exact ⟨⟨hp,h.inside,h.nonempty,fun x hx => through h.prime hp.prime hd (h.vanishes x hx)⟩,
    active h.prime hp.prime hd h.derivative,by omega⟩

theorem two_cost (h : Full f y H b u T) (g : Setup f y)
    (hp : TypeCap P n m) (hd : P ∣ ρ H)
    (hl : 2*n ≤ b) (hq : TypeCap Q n m) (hq' : Q ∣ ρ H) (he : ¬P ∣ Q) :
    (T.card:ℚ) ≤ discard n m := by
  obtain ⟨g'⟩ := setup_lift L g
  exact (full h hp hd hl).intersection g' (flat_mem.mpr ⟨hq.degree.le,hq.index.le⟩) he
    (fun z hz => through h.prime hq.prime hq' (h.vanishes z hz))

end Pine71.Factors
end
end

/- AsterTrial71 -/
section
/-! Numerical requirements on an entire test. The width limits specify exactly where a further argument may be needed. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

open Factors

structure Trial where
  c : ℕ
  r : ℕ
  t : ℕ
  z : ℕ
  limits : List ℕ
deriving DecidableEq

namespace Trial
variable {W : Trial}

def price (W : Trial) (u : ℕ) := W.c*u*1000000000000
def limit (W : Trial) (u : ℕ) := W.limits[u-3]?.getD 0
def width (W : Trial) := 275-W.r

def Conditions (W : Trial) (b u : ℕ) :=
  3 ≤ u ∧ u ≤ 3*b ∧ b+W.r ≤ 275 ∧ u+W.t ≤ 120

structure Checked (W : Trial) : Prop where
  rate : 0 < W.c
  project : ∀ u : ℕ,0 < u → u+W.t ≤ 120 →
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u
  localPrice : ∀ b u, W.Conditions b u → W.limit u < b →
    Afford b u W.r W.t W.z (W.price u)
  foreign : ∀ b u,3 ≤ u → u ≤ 3*b → 2*b+W.r ≤ 275 → 2*u+W.t ≤ 120 →
    discard b u < W.price (2*u) ∨ Plain b u W.r W.t W.z (W.price (2*u))

theorem price_mono (W : Trial) (hu : u ≤ v) : W.price u ≤ W.price v :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)

theorem price_add (W : Trial) (u v : ℕ) : W.price (u+v) = W.price u + W.price v := by
  unfold price
  ring

theorem Checked.positive (h : Checked W) (hu : 0 < u) : 0 < W.price u := by
  have := h.rate
  unfold price
  positivity

theorem Checked.full (h : Checked W) (g : Concrete k f y)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hh : Incidence f y H b u T) (hu : 0 < u)
    (hb : b+W.r ≤ 275) (hw : u+W.t ≤ 120) (hx : W.price u ≤ T.card) :
    Full f y H b u T := by
  refine ⟨hh,?_,by omega⟩
  by_contra hn
  obtain ⟨h₁,h₂⟩ := h.project u hu hw
  exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn
    (show b ≤ W.width by unfold width;omega) (Nat.sub_le ..) h₁))

end Trial
end Pine71.Layers
end
end

/- AsterFocus71 -/
section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

open Factors
namespace Trial.Checked
variable {W : Trial}
  {L : Type} [Field L] [Algebra E L] [IsGalois E L] [IsSepClosed L]
  [CharP L 2130706433] [Infinite L]

local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

theorem descent (h : W.Checked) (g : Setup f y) (hh : Full f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hb : b+W.r ≤ 275) (hw : u+W.t ≤ 120) (hx : W.price u ≤ T.card) :
    Prime (ρ H) := by
  by_contra hn
  obtain ⟨P,hP,hp'⟩ := first_factor (L:=L) hh.toTypeCap
  have ht : TypeCap P P.totalDegree (idx P) := ⟨hP,rfl,rfl⟩
  obtain ⟨hb',hu',Q,hQ,hq,hq'⟩ := paired hh.toTypeCap ht hp' hn
  have hg := Factors.full hh ht hp' hb'
  have hx' := (W.price_mono hu').trans hx
  rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) with he|he
  · exact he.not_ge ((Nat.cast_le.mpr hx').trans (two_cost hh g ht hp' hb' hQ hq hq'))
  obtain ⟨g'⟩ := setup_lift L g
  have hd' (x) (h₀ : x ∈ T) : eval (extended L y x) (ρ D) ≠ 0 := by
    rw [extended,eval_base]
    exact (map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
  exact hx'.not_gt (hg.plain g' (lift_prior hp) hd'
    (accessible hP hg.derivative) (h.positive (by have := hg.low;omega)) he)

theorem focus (h : W.Checked) (g : Concrete k f y) (hh : Incidence f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hu : 0 < u) (hb : b+W.r ≤ 275) (hw : u+W.t ≤ 120)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hx : W.price u ≤ T.card) :
    Full f y H b u T ∧ Accessible (Ideal.span {H}) ∧ b ≤ W.limit u := by
  have hf := h.full g hF hm hh hu hb hw hx
  let L := SeparableClosure E
  let _ : Infinite L := Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
  let _ : CharP L 2130706433 := charP_of_injective_ringHom (algebraMap E L).injective _
  have hL := h.descent (L:=L) g.toSetup hf hp hd hb hw hx
  have ha := Accessible.of_map hh.prime hL hf.derivative
  refine ⟨hf,ha,le_of_not_gt fun hn => ?_⟩
  exact hx.not_gt (hf.afford g hp hd ha hF hm (h.positive hu)
    (h.localPrice _ _ ⟨hf.low,hh.index_le,hb,hw⟩ hn))

end Trial.Checked
end Pine71.Layers
end
end

/- AsterLocalPrime71 -/
section
/-! A physical prime of positive jet degree remains prime over the rational function field. Its divisibility also contracts. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

attribute [local instance] MvPolynomial.algebraMvPolynomial

abbrev den (k : Type) [Field k] :=
  (nonZeroDivisors (Polynomial k)).map (MvPolynomial.C (σ:=Coord))

theorem base_inj : Function.Injective toE :=
  MvPolynomial.map_injective _ (IsFractionRing.injective ..)

theorem base_ne (h : H ≠ 0) : toE H ≠ 0 := (map_ne_zero_iff _ base_inj).mpr h

theorem base_support (H : MvPolynomial Coord (Polynomial k)) :
    (toE H).support = H.support := support_map_of_injective _ (IsFractionRing.injective ..)

theorem base_degree (H : MvPolynomial Coord (Polynomial k)) :
    (toE H).totalDegree = H.totalDegree := by rw [totalDegree,totalDegree,base_support]

def index (H : MvPolynomial Coord (Polynomial k)) := weightedTotalDegree Fin.val H

theorem base_index (H : MvPolynomial Coord (Polynomial k)) :
    idx (toE H) = index H := by
  unfold idx index weightedTotalDegree
  rw [base_support]

theorem disjoint (h : 0 < H.totalDegree) :
    Disjoint (den k : Set (MvPolynomial Coord (Polynomial k))) (Ideal.span {H}) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ hh
  have hn : MvPolynomial.C p ≠ (0 : MvPolynomial Coord (Polynomial k)) :=
    (map_ne_zero_iff _ (C_injective _ _)).mpr (nonZeroDivisors.ne_zero hp)
  obtain ⟨F,hF⟩ := Ideal.mem_span_singleton.mp hh
  have h' : H*F ≠ 0 := hF ▸ hn
  have he := congrArg MvPolynomial.totalDegree hF
  rw [totalDegree_C,totalDegree_mul_of_isDomain
    (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')] at he
  omega

theorem local_prime (h : Prime H) (hd : 0 < H.totalDegree) : Prime (toE H) := by
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
    _ (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
  rw [Ideal.map_span,Set.image_singleton,algebraMap_def] at hp
  exact (Ideal.span_singleton_prime (base_ne h.ne_zero)).mp hp

theorem local_dvd (h : Prime H) (hd : 0 < H.totalDegree) :
    toE H ∣ toE F ↔ H ∣ F := by
  have hc := IsLocalization.under_map_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
    (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
  rw [Ideal.map_span,Set.image_singleton] at hc
  rw [←Ideal.mem_span_singleton,←Ideal.mem_span_singleton,←hc]
  rfl

end Pine71.Raw
end
end

/- AsterWide71 -/
section
/-! Introduce the physical variable as an additional monomial coordinate. This makes the exact weighted physical height a weighted total degree. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

def flip : MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k) :=
  eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i => Polynomial.C (MvPolynomial.X i))

theorem flip_C (p : Polynomial k) :
    flip (MvPolynomial.C p) = Polynomial.map MvPolynomial.C p :=
  eval₂Hom_C ..

theorem flip_X (i : Coord) :
    flip (MvPolynomial.X i : MvPolynomial Coord (Polynomial k)) =
      Polynomial.C (MvPolynomial.X i) :=
  by rw [flip,MvPolynomial.eval₂Hom_X']

theorem flip_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    ((flip F).coeff n).coeff a = (F.coeff a).coeff n := by
  induction F using MvPolynomial.induction_on generalizing a with
  | C p =>
    rw [flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add F G ih ih' =>
    rw [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ih,ih',MvPolynomial.coeff_add,Polynomial.coeff_add]
  | mul_X F i ih =>
    rw [map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
    split <;> simp [ih]

def wide : MvPolynomial Coord (Polynomial k) →+* MvPolynomial (Option Coord) k :=
  (optionEquivLeft k Coord).symm.toRingEquiv.toRingHom.comp flip

theorem wide_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    (wide F).coeff (a.optionElim n) = (F.coeff a).coeff n := by
  rw [←optionEquivLeft_coeff_coeff,←flip_coeff]
  change (((optionEquivLeft k Coord) ((optionEquivLeft k Coord).symm (flip F))).coeff n).coeff a = _
  rw [AlgEquiv.apply_symm_apply]

theorem wide_ne (h : F ≠ 0) : wide F ≠ 0 := by
  intro he
  apply h
  ext a n
  rw [←wide_coeff,he]
  simp

def weight (d : ℕ) (i : Option Coord) := i.elim 1 (fun _ => d)

theorem weight_eq (d n : ℕ) (a : Coord →₀ ℕ) :
    Finsupp.weight (weight d) (a.optionElim n) = n + d*a.degree := by
  rw [Finsupp.weight_eq_sum,Fintype.sum_option,Finsupp.degree_eq_weight_one,
    Finsupp.weight_eq_sum]
  simp only [weight,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some,
    Option.elim_none,Option.elim_some,smul_eq_mul,mul_one,mul_sum]
  exact congrArg (n+·) (sum_congr rfl (fun i _ => Nat.mul_comm ..))

end Pine71.Raw
end
end

end
end UnitArc020

section UnitMidGate
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s : ℚ} {l : ℕ}

def MidvRate (u : ℕ) := if u ≤ 40 then 76 else max 95 (2*u-5)
def MidsRate (b u : ℕ) := max (33*MidvRate u/20) (2*(b-1))

def MidcostH (b u : ℕ) (s : ℚ) : ℚ :=
  let v : ℚ := MidvRate u
  ((6*b-11*u)*20*v+18*u*s)*v^2

def MidcostM (b u : ℕ) (s : ℚ) (a w : ℕ) : ℚ :=
  let v : ℚ := MidvRate u
  v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure MidGauge (B : Box Coord) (b u l : ℕ) (s : ℚ) : Prop extends Room B where
  speed : Speeds B l (MidsRate b u) (MidvRate u)
  scale : l ≤ 22000
  multiple : 3 ∣ l
  hor : (B.a:ℚ)*20 = l*s
  vert : B.b = l*MidvRate u
  low : 3 ≤ u
  high : b ≤ 275

namespace MidGauge
variable (h : MidGauge B b u l s)
include h

theorem volume_eq : strength B l b u = MidcostH b u s := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold strength Census.volume MidcostH
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

theorem mixed_eq (a w : ℕ) : charge B l b u a w = MidcostM b u s a w := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold charge mixed MidcostM
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

end MidGauge

theorem Midgauge {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 275)
    (hv : 33*(MidvRate u:ℚ) ≤ s) (hs : 40*((b-1:ℕ):ℚ) ≤ s)
    (hl : 1 ≤ l) (hl' : l ≤ 275) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, MidGauge B b u l s := by
  have h₁ : 33*(l*MidvRate u) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
    exact_mod_cast (show 33*((l:ℚ)*MidvRate u) ≤ (j:ℚ) by linarith only [hh,he])
  have h₂ : 40*(l*(b-1)) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
    exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ)) ≤ (j:ℚ) by linarith only [hh,he])
  have hv' : 0 < MidvRate u := by unfold MidvRate;split <;> omega
  have hp : 0 < l*MidvRate u := by positivity
  have hm : 60*l*MidvRate u < 3*j := by rw [mul_assoc];omega
  have hn : 6*(10*l*MidvRate u) = 60*l*MidvRate u := by ring
  have hd : 6*(10*l*MidvRate u) ≤ 3*j := hn.le.trans hm.le
  have hq : 60*l*MidsRate b u ≤ 3*j := by
    unfold MidsRate
    rw [mul_max_of_nonneg _ _ (show 0 ≤ 60*l by omega)]
    refine max_le ?_ ?_
    · have h₃ : 20*(33*MidvRate u/20) ≤ 33*MidvRate u := by omega
      have h₄ := Nat.mul_le_mul_left l h₃
      rw [show 60*l*(33*MidvRate u/20) = 3*(l*(20*(33*MidvRate u/20))) by ring]
      rw [show l*(33*MidvRate u) = 33*(l*MidvRate u) by ring] at h₄
      omega
    rw [show 60*l*(2*(b-1))=120*(l*(b-1)) by ring]
    omega
  have h₀ := standard (show 0 < 10*l*MidvRate u by positivity) hd
  refine ⟨scalarBox _ _ (by positivity) hd,60*l,
    ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
    ⟨h₀.first,h₀.second,by positivity,by unfold MidsRate;omega,hv',hq,hn.ge⟩,
    by omega,by omega,?_,hn,hu,hb⟩
  change ((3*j:ℕ):ℚ)*20 = ((60*l:ℕ):ℚ)*s
  push_cast
  linarith only [he]
variable {v : ℕ} {p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂ : ℚ}
variable (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
  (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂)

include hs hb he


theorem MidcostH_blend (u : ℕ) :
    MidcostH b u s = p₀*MidcostH l u s₁+q₀*MidcostH v u s₂ := by
  unfold MidcostH
  rw [hb,he]
  linear_combination -220*(u:ℚ)*(MidvRate u:ℚ)^3*hs.symm

theorem MidcostM_blend (u a w : ℕ) :
    MidcostM b u s a w = p₀*MidcostM l u s₁ a w+q₀*MidcostM v u s₂ a w := by
  unfold MidcostM
  rw [hb,he]
  linear_combination 20*(MidvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Midself_blend (u : ℕ) :
    MidcostM b u s b u = p₀*MidcostM l u s₁ l u+q₀*MidcostM v u s₂ v u := by
  unfold MidcostM
  rw [hb,he]
  linear_combination -220*(u:ℚ)^2*(MidvRate u:ℚ)^2*hs.symm

theorem Midcenter_blend (u a w r t z : ℕ) (ε : ℚ) :
    MidcostM b u s (a+3) (w+3) + ε + z*MidcostM b u s r t =
      p₀*(MidcostM l u s₁ (a+3) (w+3) + ε + z*MidcostM l u s₁ r t)+
      q₀*(MidcostM v u s₂ (a+3) (w+3) + ε + z*MidcostM v u s₂ r t) := by
  rw [MidcostM_blend hs hb he,MidcostM_blend hs hb he]
  linear_combination ε*hs.symm

end Pine71.Layers
end
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {p₀ q₀ s s₁ s₂ κ ε τ f σ : ℚ} {l v : ℕ}

variable {L₀ : ℕ}

structure MidGate (a w b u r t z n m L₀ : ℕ) (s f κ ε τ σ : ℚ) : Prop where
  first : 33*(MidvRate u:ℚ) ≤ s
  second : 40*(b:ℚ) ≤ s+40
  pos : 0 < MidcostH b u s
  cap : MidcostM b u s b u ≤ κ
  horizontal : ((a+3:ℕ):ℚ)*20 ≤ τ*s
  vertical : ((w+3:ℕ):ℚ) ≤ τ*MidvRate u
  margin : 117790*MidcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6) ≤ ε^2*f
  valid : Valid (MidcostH b u s) (MidcostM b u s b u) (MidcostM b u s r t)
    (MidcostM b u s (a+3) (w+3) + ε + z*MidcostM b u s r t) (density f n)
    (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
  size : a ≤ 144500

namespace MidGate

theorem blend (h₁ : MidGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
    (h₂ : MidGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂) :
    MidGate a w b u r t z n m L₀ s f κ ε τ σ := by
  have hh := MidcostH_blend hs hb he u
  have hk := Midself_blend hs hb he u
  have hm := MidcostM_blend hs hb he u (a+3) (w+3)
  have h₀ := blend_pos h₁.pos h₂.pos hp hq hs hh
  refine ⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
    blend_le h₁.second h₂.second hp hq ?_ ?_,h₀,
    blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
    blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
    blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
    Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
      (MidcostM_blend hs hb he ..) (Midcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
  · rw [hb];ring
  · rw [he];linarith only [hs]
  · rw [he];ring
  rw [hm];ring

variable (h : MidGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 275)
    (hl : 1 ≤ l) (hl' : l ≤ 275) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, MidGauge B b u l s := by
  apply Midgauge hu hb h.first _ hl hl' he
  rcases b with _|b
  · simp only [Nat.zero_sub,Nat.cast_zero,mul_zero]
    exact le_trans (by positivity) h.first
  have hh := h.second
  rw [Nat.add_sub_cancel]
  push_cast at hh
  linarith only [hh]

theorem fit (hg : MidGauge B b u l s) (ht : 0 ≤ τ) (hε : 0 < ε) :
    Margin B b u l a w n f κ ε := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨hε,τ,ht,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have h₁ := mul_le_mul_of_nonneg_left h.horizontal hl.le
    have h₂ := congrArg (fun x => τ*x) hg.hor
    linarith only [h₁,h₂]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    exact h.vertical
  rw [hg.mixed_eq]
  exact h.margin

end MidGate

end Pine71.Layers
end
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l v : ℕ}

def MidLicensed (a w b u r t z n : ℕ) (f σ : ℚ) : Prop :=
  ∃ (B : Box Coord) (l m L₀ : ℕ) (s κ ε τ : ℚ),
    b ≤ m ∧ 0 < L₀ ∧ L₀ ≤ b ∧ 0 < ε ∧ 0 ≤ τ ∧ MidGauge B b u l s ∧ MidGate a w b u r t z n m L₀ s f κ ε τ σ
theorem MidLicensed.between {s₁ s₂ : ℕ} (hl₀ : 0 < l)
    (h₁ : MidGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
    (h₂ : MidGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hu : 3 ≤ u) (hc : v ≤ 275) (hl : l ≤ b) (hv : b ≤ v) :
    MidLicensed a w b u r t z n f σ := by
  obtain ⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩ := bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
  have hh := MidGate.blend h₁ h₂ hp hq hs hb rfl
  obtain ⟨B,l,hg⟩ := hh.gauge_for hu (hv.trans hc) hi hi' he
  exact ⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end Pine71.Layers
end
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l : ℕ} {P : ℕ → MvPolynomial Coord E → Prop}
  [Infinite E]

theorem MidGate.deny {L₀ : ℕ} (h : MidGate a w b u r t z n m L₀ s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m) (hl₀ : 0 < L₀) (hb₀ : L₀ ≤ b)
    (hg : MidGauge B b u l s)
    (ht : Tested B H b u l S y e f κ)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0) : False := by
  subst n
  have h₀ : 0 < strength B l b u := hg.volume_eq.symm ▸ h.pos
  have h₁ := hh.account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
  have h₂ := h.valid S e hS' (fun x hx =>
    ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
      have hd := ht.model.degree
      rw [hg.first,one_weight] at hd
      exact hd.le) hm)⟩) ht.budget
  simp only [center,hg.volume_eq,hg.mixed_eq] at h₁
  exact h₂.not_ge h₁

theorem MidLicensed.deny (h : MidLicensed a w b u r t z n f σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < f)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ} {s : ℚ}, MidGauge B b u l s →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (f/(l:ℚ)^2) (117790/(l:ℚ))) : False := by
  obtain ⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc hg e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Pine71.Layers
end
end UnitMidGate

section UnitFourthGate
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s : ℚ} {l : ℕ}

def FastvRate (u : ℕ) := if u ≤ 95 then 185 else 187
def FastsRate (_ _ : ℕ) := 442

def FastcostH (b u : ℕ) (s : ℚ) : ℚ :=
  let v : ℚ := FastvRate u
  ((6*b-11*u)*20*v+18*u*s)*v^2

def FastcostM (b u : ℕ) (s : ℚ) (a w : ℕ) : ℚ :=
  let v : ℚ := FastvRate u
  v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure FastGauge (B : Box Coord) (b u l : ℕ) (s : ℚ) : Prop extends Room B where
  speed : Speeds B l (FastsRate b u) (FastvRate u)
  scale : l ≤ 22000
  multiple : 3 ∣ l
  hor : (B.a:ℚ)*20 = l*s
  vert : B.b = l*FastvRate u
  low : 3 ≤ u
  high : b ≤ 275

namespace FastGauge
variable (h : FastGauge B b u l s)
include h

theorem volume_eq : strength B l b u = FastcostH b u s := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold strength Census.volume FastcostH
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

theorem mixed_eq (a w : ℕ) : charge B l b u a w = FastcostM b u s a w := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold charge mixed FastcostM
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

end FastGauge

theorem Fastgauge {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 275)
    (hv : 33*(FastvRate u:ℚ) ≤ s) (hs : 8840 ≤ s)
    (hl : 1 ≤ l) (hl' : l ≤ 275) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, FastGauge B b u l s := by
  have h₁ : 33*(l*FastvRate u) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
    exact_mod_cast (show 33*((l:ℚ)*FastvRate u) ≤ (j:ℚ) by linarith only [hh,he])
  have h₂ : 8840*l ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
    exact_mod_cast (show 8840*(l:ℚ) ≤ (j:ℚ) by linarith only [hh,he])
  have hv' : 0 < FastvRate u := by unfold FastvRate;split <;> omega
  have hp : 0 < l*FastvRate u := by positivity
  have hm : 60*l*FastvRate u < 3*j := by rw [mul_assoc];omega
  have hn : 6*(10*l*FastvRate u) = 60*l*FastvRate u := by ring
  have hd : 6*(10*l*FastvRate u) ≤ 3*j := hn.le.trans hm.le
  have hq : 60*l*FastsRate b u ≤ 3*j := by
    unfold FastsRate
    omega
  have h₀ := standard (show 0 < 10*l*FastvRate u by positivity) hd
  refine ⟨scalarBox _ _ (by positivity) hd,60*l,
    ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
    ⟨h₀.first,h₀.second,by positivity,by unfold FastsRate;omega,hv',hq,hn.ge⟩,
    by omega,by omega,?_,hn,hu,hb⟩
  change ((3*j:ℕ):ℚ)*20 = ((60*l:ℕ):ℚ)*s
  push_cast
  linarith only [he]
variable {v : ℕ} {p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂ : ℚ}
variable (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
  (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂)

include hs hb he


theorem FastcostH_blend (u : ℕ) :
    FastcostH b u s = p₀*FastcostH l u s₁+q₀*FastcostH v u s₂ := by
  unfold FastcostH
  rw [hb,he]
  linear_combination -220*(u:ℚ)*(FastvRate u:ℚ)^3*hs.symm

theorem FastcostM_blend (u a w : ℕ) :
    FastcostM b u s a w = p₀*FastcostM l u s₁ a w+q₀*FastcostM v u s₂ a w := by
  unfold FastcostM
  rw [hb,he]
  linear_combination 20*(FastvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Fastself_blend (u : ℕ) :
    FastcostM b u s b u = p₀*FastcostM l u s₁ l u+q₀*FastcostM v u s₂ v u := by
  unfold FastcostM
  rw [hb,he]
  linear_combination -220*(u:ℚ)^2*(FastvRate u:ℚ)^2*hs.symm

theorem Fastcenter_blend (u a w r t z : ℕ) (ε : ℚ) :
    FastcostM b u s (a+3) (w+3) + ε + z*FastcostM b u s r t =
      p₀*(FastcostM l u s₁ (a+3) (w+3) + ε + z*FastcostM l u s₁ r t)+
      q₀*(FastcostM v u s₂ (a+3) (w+3) + ε + z*FastcostM v u s₂ r t) := by
  rw [FastcostM_blend hs hb he,FastcostM_blend hs hb he]
  linear_combination ε*hs.symm

end Pine71.Layers
end
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {p₀ q₀ s s₁ s₂ κ ε τ f σ : ℚ} {l v : ℕ}

variable {L₀ : ℕ}

structure FastGate (a w b u r t z n m L₀ : ℕ) (s f κ ε τ σ : ℚ) : Prop where
  first : 33*(FastvRate u:ℚ) ≤ s
  second : 8840 ≤ s
  pos : 0 < FastcostH b u s
  cap : FastcostM b u s b u ≤ κ
  horizontal : ((a+3:ℕ):ℚ)*20 ≤ τ*s
  vertical : ((w+3:ℕ):ℚ) ≤ τ*FastvRate u
  margin : 117790*FastcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6) ≤ ε^2*f
  valid : Valid (FastcostH b u s) (FastcostM b u s b u) (FastcostM b u s r t)
    (FastcostM b u s (a+3) (w+3) + ε + z*FastcostM b u s r t) (density f n)
    (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
  size : a ≤ 144500

namespace FastGate

theorem blend (h₁ : FastGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
    (h₂ : FastGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂) :
    FastGate a w b u r t z n m L₀ s f κ ε τ σ := by
  have hh := FastcostH_blend hs hb he u
  have hk := Fastself_blend hs hb he u
  have hm := FastcostM_blend hs hb he u (a+3) (w+3)
  have h₀ := blend_pos h₁.pos h₂.pos hp hq hs hh
  refine ⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
    blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
    blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
    blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
    blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
    Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
      (FastcostM_blend hs hb he ..) (Fastcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
  · rw [he];ring
  rw [hm];ring

variable (h : FastGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 275)
    (hl : 1 ≤ l) (hl' : l ≤ 275) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, FastGauge B b u l s := by
  exact Fastgauge hu hb h.first h.second hl hl' he

theorem fit (hg : FastGauge B b u l s) (ht : 0 ≤ τ) (hε : 0 < ε) :
    Margin B b u l a w n f κ ε := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨hε,τ,ht,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have h₁ := mul_le_mul_of_nonneg_left h.horizontal hl.le
    have h₂ := congrArg (fun x => τ*x) hg.hor
    linarith only [h₁,h₂]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    exact h.vertical
  rw [hg.mixed_eq]
  exact h.margin

end FastGate

end Pine71.Layers
end
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l v : ℕ}

def FastLicensed (a w b u r t z n : ℕ) (f σ : ℚ) : Prop :=
  ∃ (B : Box Coord) (l m L₀ : ℕ) (s κ ε τ : ℚ),
    b ≤ m ∧ 0 < L₀ ∧ L₀ ≤ b ∧ 0 < ε ∧ 0 ≤ τ ∧ FastGauge B b u l s ∧ FastGate a w b u r t z n m L₀ s f κ ε τ σ
theorem FastLicensed.between {s₁ s₂ : ℕ} (hl₀ : 0 < l)
    (h₁ : FastGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
    (h₂ : FastGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hu : 3 ≤ u) (hc : v ≤ 275) (hl : l ≤ b) (hv : b ≤ v) :
    FastLicensed a w b u r t z n f σ := by
  obtain ⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩ := bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
  have hh := FastGate.blend h₁ h₂ hp hq hs hb rfl
  obtain ⟨B,l,hg⟩ := hh.gauge_for hu (hv.trans hc) hi hi' he
  exact ⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end Pine71.Layers
end
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l : ℕ} {P : ℕ → MvPolynomial Coord E → Prop}
  [Infinite E]

theorem FastGate.deny {L₀ : ℕ} (h : FastGate a w b u r t z n m L₀ s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m) (hl₀ : 0 < L₀) (hb₀ : L₀ ≤ b)
    (hg : FastGauge B b u l s)
    (ht : Tested B H b u l S y e f κ)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0) : False := by
  subst n
  have h₀ : 0 < strength B l b u := hg.volume_eq.symm ▸ h.pos
  have h₁ := hh.account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
  have h₂ := h.valid S e hS' (fun x hx =>
    ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
      have hd := ht.model.degree
      rw [hg.first,one_weight] at hd
      exact hd.le) hm)⟩) ht.budget
  simp only [center,hg.volume_eq,hg.mixed_eq] at h₁
  exact h₂.not_ge h₁

theorem FastLicensed.deny (h : FastLicensed a w b u r t z n f σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < f)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ} {s : ℚ}, FastGauge B b u l s →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (f/(l:ℚ)^2) (117790/(l:ℚ))) : False := by
  obtain ⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc hg e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Pine71.Layers
end
end UnitFourthGate

section UnitBasinGate
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s : ℚ} {l : ℕ}

def DeepvRate (u : ℕ) := if u ≤ 95 then 193 else 193
def DeepsRate (_ _ : ℕ) := 444

def DeepcostH (b u : ℕ) (s : ℚ) : ℚ :=
  let v : ℚ := DeepvRate u
  ((6*b-11*u)*20*v+18*u*s)*v^2

def DeepcostM (b u : ℕ) (s : ℚ) (a w : ℕ) : ℚ :=
  let v : ℚ := DeepvRate u
  v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure DeepGauge (B : Box Coord) (b u l : ℕ) (s : ℚ) : Prop extends Room B where
  speed : Speeds B l (DeepsRate b u) (DeepvRate u)
  scale : l ≤ 22000
  multiple : 3 ∣ l
  hor : (B.a:ℚ)*20 = l*s
  vert : B.b = l*DeepvRate u
  low : 3 ≤ u
  high : b ≤ 275

namespace DeepGauge
variable (h : DeepGauge B b u l s)
include h

theorem volume_eq : strength B l b u = DeepcostH b u s := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold strength Census.volume DeepcostH
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

theorem mixed_eq (a w : ℕ) : charge B l b u a w = DeepcostM b u s a w := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold charge mixed DeepcostM
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

end DeepGauge

theorem Deepgauge {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 275)
    (hv : 33*(DeepvRate u:ℚ) ≤ s) (hs : 8880 ≤ s)
    (hl : 1 ≤ l) (hl' : l ≤ 275) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, DeepGauge B b u l s := by
  have h₁ : 33*(l*DeepvRate u) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
    exact_mod_cast (show 33*((l:ℚ)*DeepvRate u) ≤ (j:ℚ) by linarith only [hh,he])
  have h₂ : 8880*l ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
    exact_mod_cast (show 8880*(l:ℚ) ≤ (j:ℚ) by linarith only [hh,he])
  have hv' : 0 < DeepvRate u := by unfold DeepvRate;split <;> omega
  have hp : 0 < l*DeepvRate u := by positivity
  have hm : 60*l*DeepvRate u < 3*j := by rw [mul_assoc];omega
  have hn : 6*(10*l*DeepvRate u) = 60*l*DeepvRate u := by ring
  have hd : 6*(10*l*DeepvRate u) ≤ 3*j := hn.le.trans hm.le
  have hq : 60*l*DeepsRate b u ≤ 3*j := by
    unfold DeepsRate
    omega
  have h₀ := standard (show 0 < 10*l*DeepvRate u by positivity) hd
  refine ⟨scalarBox _ _ (by positivity) hd,60*l,
    ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
    ⟨h₀.first,h₀.second,by positivity,by unfold DeepsRate;omega,hv',hq,hn.ge⟩,
    by omega,by omega,?_,hn,hu,hb⟩
  change ((3*j:ℕ):ℚ)*20 = ((60*l:ℕ):ℚ)*s
  push_cast
  linarith only [he]
variable {v : ℕ} {p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂ : ℚ}
variable (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
  (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂)

include hs hb he


theorem DeepcostH_blend (u : ℕ) :
    DeepcostH b u s = p₀*DeepcostH l u s₁+q₀*DeepcostH v u s₂ := by
  unfold DeepcostH
  rw [hb,he]
  linear_combination -220*(u:ℚ)*(DeepvRate u:ℚ)^3*hs.symm

theorem DeepcostM_blend (u a w : ℕ) :
    DeepcostM b u s a w = p₀*DeepcostM l u s₁ a w+q₀*DeepcostM v u s₂ a w := by
  unfold DeepcostM
  rw [hb,he]
  linear_combination 20*(DeepvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Deepself_blend (u : ℕ) :
    DeepcostM b u s b u = p₀*DeepcostM l u s₁ l u+q₀*DeepcostM v u s₂ v u := by
  unfold DeepcostM
  rw [hb,he]
  linear_combination -220*(u:ℚ)^2*(DeepvRate u:ℚ)^2*hs.symm

theorem Deepcenter_blend (u a w r t z : ℕ) (ε : ℚ) :
    DeepcostM b u s (a+3) (w+3) + ε + z*DeepcostM b u s r t =
      p₀*(DeepcostM l u s₁ (a+3) (w+3) + ε + z*DeepcostM l u s₁ r t)+
      q₀*(DeepcostM v u s₂ (a+3) (w+3) + ε + z*DeepcostM v u s₂ r t) := by
  rw [DeepcostM_blend hs hb he,DeepcostM_blend hs hb he]
  linear_combination ε*hs.symm

end Pine71.Layers
end
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {p₀ q₀ s s₁ s₂ κ ε τ f σ : ℚ} {l v : ℕ}

variable {L₀ : ℕ}

structure DeepGate (a w b u r t z n m L₀ : ℕ) (s f κ ε τ σ : ℚ) : Prop where
  first : 33*(DeepvRate u:ℚ) ≤ s
  second : 8880 ≤ s
  pos : 0 < DeepcostH b u s
  cap : DeepcostM b u s b u ≤ κ
  horizontal : ((a+3:ℕ):ℚ)*20 ≤ τ*s
  vertical : ((w+3:ℕ):ℚ) ≤ τ*DeepvRate u
  margin : 117790*DeepcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6) ≤ ε^2*f
  valid : Valid (DeepcostH b u s) (DeepcostM b u s b u) (DeepcostM b u s r t)
    (DeepcostM b u s (a+3) (w+3) + ε + z*DeepcostM b u s r t) (density f n)
    (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
  size : a ≤ 144500

namespace DeepGate

theorem blend (h₁ : DeepGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
    (h₂ : DeepGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂) :
    DeepGate a w b u r t z n m L₀ s f κ ε τ σ := by
  have hh := DeepcostH_blend hs hb he u
  have hk := Deepself_blend hs hb he u
  have hm := DeepcostM_blend hs hb he u (a+3) (w+3)
  have h₀ := blend_pos h₁.pos h₂.pos hp hq hs hh
  refine ⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
    blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
    blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
    blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
    blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
    Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
      (DeepcostM_blend hs hb he ..) (Deepcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
  · rw [he];ring
  rw [hm];ring

variable (h : DeepGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 275)
    (hl : 1 ≤ l) (hl' : l ≤ 275) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, DeepGauge B b u l s := by
  exact Deepgauge hu hb h.first h.second hl hl' he

theorem fit (hg : DeepGauge B b u l s) (ht : 0 ≤ τ) (hε : 0 < ε) :
    Margin B b u l a w n f κ ε := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨hε,τ,ht,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have h₁ := mul_le_mul_of_nonneg_left h.horizontal hl.le
    have h₂ := congrArg (fun x => τ*x) hg.hor
    linarith only [h₁,h₂]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    exact h.vertical
  rw [hg.mixed_eq]
  exact h.margin

end DeepGate

end Pine71.Layers
end
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l v : ℕ}

def DeepLicensed (a w b u r t z n : ℕ) (f σ : ℚ) : Prop :=
  ∃ (B : Box Coord) (l m L₀ : ℕ) (s κ ε τ : ℚ),
    b ≤ m ∧ 0 < L₀ ∧ L₀ ≤ b ∧ 0 < ε ∧ 0 ≤ τ ∧ DeepGauge B b u l s ∧ DeepGate a w b u r t z n m L₀ s f κ ε τ σ
theorem DeepLicensed.between {s₁ s₂ : ℕ} (hl₀ : 0 < l)
    (h₁ : DeepGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
    (h₂ : DeepGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hu : 3 ≤ u) (hc : v ≤ 275) (hl : l ≤ b) (hv : b ≤ v) :
    DeepLicensed a w b u r t z n f σ := by
  obtain ⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩ := bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
  have hh := DeepGate.blend h₁ h₂ hp hq hs hb rfl
  obtain ⟨B,l,hg⟩ := hh.gauge_for hu (hv.trans hc) hi hi' he
  exact ⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end Pine71.Layers
end
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l : ℕ} {P : ℕ → MvPolynomial Coord E → Prop}
  [Infinite E]

theorem DeepGate.deny {L₀ : ℕ} (h : DeepGate a w b u r t z n m L₀ s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m) (hl₀ : 0 < L₀) (hb₀ : L₀ ≤ b)
    (hg : DeepGauge B b u l s)
    (ht : Tested B H b u l S y e f κ)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0) : False := by
  subst n
  have h₀ : 0 < strength B l b u := hg.volume_eq.symm ▸ h.pos
  have h₁ := hh.account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
  have h₂ := h.valid S e hS' (fun x hx =>
    ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
      have hd := ht.model.degree
      rw [hg.first,one_weight] at hd
      exact hd.le) hm)⟩) ht.budget
  simp only [center,hg.volume_eq,hg.mixed_eq] at h₁
  exact h₂.not_ge h₁

theorem DeepLicensed.deny (h : DeepLicensed a w b u r t z n f σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < f)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ} {s : ℚ}, DeepGauge B b u l s →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (f/(l:ℚ)^2) (117790/(l:ℚ))) : False := by
  obtain ⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc hg e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Pine71.Layers
end
end UnitBasinGate
