-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import ProximityPrize.SubmissionLower.PlaneGuard
import ProximityPrize.SubmissionLower.Slateord7_8
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import ProximityPrize.SubmissionLower.Scalar020
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71

noncomputable section
namespace Aster71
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

def stripFee (s v : ℕ) : ℕ :=
  if v ≤ s ∧ 25 ≤ v ∧ s ≤ 438 ∧ 75573 ≤ Trace.scalarFee s v then Trace.scalarFee s v * 75298 + 117790 else 7718000000

theorem stripFee_pos (s v : ℕ) : 0 < stripFee s v := by
  unfold stripFee
  split <;> omega

theorem plane_strip (hm : Model B₀ R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T i₀ n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n)
    (hvar : i₀ ∈ R.vars) (ha : active R i₀) (hi : i₀ < 3)
    (hz : ∀ z ∈ T, ∀ i : Coord, i₀ < i → j₀ z i = 0)
    (hs : Speeds B₀ 6 s v₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(u₀-i₀.val)+1 ≤ v₀)
    (hdeg : b₀ ≤ 229) (hR : ShortEq k R) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((stripFee s v₀:ℚ)/(6:ℚ)^2) := by
  have hl : Law R i₀ b₀ u₀ := ⟨hm.law.ordinary,hm.law.index,ha⟩
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hc₀ := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  have hx := hr.bounds.2.2.1
  have hn := hd.length
  intro P hP hprime hdim
  let U := incident P T j₀
  let C₀ := (r.c+1:ℚ)/6
  have hpos : 0 < (Trace.scalarFee s v₀:ℚ) := by
    exact_mod_cast (show 0 < Trace.scalarFee s v₀ by unfold Trace.scalarFee; decide)
  let A : ℚ := if v₀ ≤ s ∧ 25 ≤ v₀ ∧ s ≤ 438 ∧ 75573 ≤ Trace.scalarFee s v₀ then ((Trace.scalarFee s v₀:ℚ)*75298)/6^2 else C₀*((r.surface:ℚ)/6)
  have hc' : (r.c:ℚ)+1 ≤ 117790 := by exact_mod_cast (show r.c+1 ≤ 117790 by have := hr.tight;omega)
  have ha' : C₀*(47000/6) ≤ A := by
    unfold A
    split
    · rename_i hcost
      have hmin : (75573:ℚ) ≤ Trace.scalarFee s v₀ := by exact_mod_cast hcost.2.2.2
      unfold C₀
      linarith only [hc',hmin]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by exact_mod_cast (show 47000 ≤ r.surface by omega)) (by norm_num)) (by unfold C₀;positivity)
  have hent : A+C₀*(1/6) ≤ (stripFee s v₀:ℚ)/6^2 := by
    unfold stripFee A
    split
    · unfold C₀;push_cast;linarith only [hc']
    exact (hr.scalar_end (l:=6)).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hdirect : A ≤ (stripFee s v₀:ℚ)/6^2 := le_trans (le_add_of_nonneg_right
    (by unfold C₀;positivity)) hent
  let M := coeff (B₀.chart E) P 2
  have hm₀ : 0 ≤ M := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hU : U ⊆ T := incident_sub
  have hv (z : K) (hu : z ∈ U) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hu).2
  have h := hj.sub hU (le_refl i₀)
  have hc := ((h.curve hl hvar (by omega : b₀<2130706433) hs hb hw hr (by omega) (by omega)).restrict hP)
  have hbase := hP (Ideal.mem_span_singleton_self R)
  rw [←load_incident]
  by_cases hh : Cap (load P U j₀ (fun _ => 1)) 2 (A*M)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hdirect hm₀)
  have he : Heavy B₀ P U j₀ s v₀ 6 C₀ 47000 :=
    ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,fun h₀ =>
      hh (cap_mono h₀ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
  have htop (i : Coord) (hi' : i₀ < i) : MvPolynomial.X i ∈ P := by
    apply he.contains (hs.ordinary_charge _) (t:=1) (by decide)
    · rw [totalDegree_X];omega
    intro z hu
    rw [thick_one,aeval_eq_eval,eval_X,hz _ (hU hu) _ hi']
  have h₃ := htop 3 hi
  have ha₂ : active R 2 := fun a ha' => (ha _ ha').trans (by omega)
  have hi₂ : i₀ = 2 := by
    by_contra hne
    have hh' : i₀ < 2 := by omega
    have hm' := Plane.divisible hprime hdim h₃ hm.prime hbase ha₂ (htop 2 hh')
      (by simp [active])
    obtain ⟨F,hf⟩ := Ideal.mem_span_singleton.mp hm'
    have hh'' := congrArg (pderiv 2) hf
    rw [pderiv_X_self,pderiv_mul,ha.silent hh',zero_mul,zero_add] at hh''
    exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hh''⟩)
  subst i₀
  have hsep : pderiv 2 R ∉ P := fun h' =>
    partial_out (active_partial (hl.ordinary.trans_lt (by omega : b₀ < 2130706433)) hvar)
      (Plane.divisible hprime hdim h₃ hm.prime hbase ha₂ h' (active_pd ha₂))
  let S := U.filter (fun z => eval (j₀ z) (pderiv 2 R) ≠ 0)
  have hS : S ⊆ U := filter_subset _ _
  have hcap : Cap (load P S j₀ (fun _ => 1)) 2 (A*M) := by
    by_contra h'
    have he' : Heavy B₀ P S j₀ s v₀ 6 C₀ 47000 :=
      ⟨hprime,hdim,fun z hu => hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,fun h₀ =>
        h' (cap_mono h₀ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
    have hj' := h.sub hS le_rfl
    have hreg (z : K) (hu : z ∈ S) : (planeMotion d R).Regular d (j₀ z) := by
      have hm' : eval (j₀ z) R = 0 := by
        rw [←aeval_eq_eval];exact hv z (hS hu) _ hbase
      have heq : freeze 2 (j₀ z) = j₀ z := by
        funext i
        unfold freeze
        split
        · rfl
        exact (hz _ (hU (hS hu)) _ (by omega)).symm
      have ha' := (hj'.aligned z hu).regular ha hm' (mem_filter.mp hu).2
      rwa [heq] at ha'
    have h₁ : (planeMotion d R).Small B₀.S s := by
      rw [hs.first];exact hl.first hs.ordinary hb
    have h₂ : (planeMotion d R).Small B₀.T v₀ := by
      rw [hs.second];exact hl.second hw
    have htan := Plane.tangent (d:=d) hprime hdim h₃ hm.prime hbase ha
    obtain ⟨κ',hι⟩ := hd.inclusion
    have hwidth : 6*v₀ ≤ B₀.a := hs.vertical.trans hm.room.flat.le
    have hneq : (planeMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ P := by
      intro hsing
      have hg : PlaneStable P S b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R 47000 :=
        ⟨he',hj',h₃,hbase,hsep,hreg,h₁,h₂,htan,hsing⟩
      refine hg.scalar_closed le_rfl hι hd.deriv hd.char hr (by omega) hd.upper hs.index (by decide)
        (by decide) hs.second ?_ hs.vertical hR
        (chart_two hbase hR hm.prime (outside hm.prime (ha.silent (by decide))) h₃
          (Or.inl (Plane.short_top k)))
      intro i
      rw [hs.first,mul_one]
      exact hwidth
    apply hneq
    by_cases hsp : v₀ ≤ s ∧ 25 ≤ v₀ ∧ s ≤ 438 ∧ 75573 ≤ Trace.scalarFee s v₀
    · have hc₂ := Trace.scalar_rate_7116 hj' hs hι hd.deriv hd.char hr (by omega) hd.upper (by decide)
        (by decide) hwidth hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2 hprime hdim h₃ htan h₁ h₂ hreg hbase hm.prime
        (hm.law.ordinary.trans hdeg) hR ha (fun z hz => (mem_filter.mp hz).2) hneq
      have hm' : ((Trace.scalarFee s v₀:ℚ)/(6:ℚ))*(r.surface/6) ≤ A := by
        rw [show A = ((Trace.scalarFee s v₀:ℚ)*75298)/6^2 from if_pos hsp]
        linarith only [mul_le_mul_of_nonneg_left
          (show (r.surface:ℚ) ≤ 75298 by exact_mod_cast hr.ceiling.trans (by decide)) hpos.le]
      have heavy : Heavy B₀ P S j₀ s v₀ 6 ((Trace.scalarFee s v₀:ℚ)/(6:ℚ)) r.surface :=
        ⟨hprime,hdim,fun z hu => hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,
          by positivity,hc₂,fun h₀ => h' (cap_mono h₀ (fun _ => le_rfl)
            (mul_le_mul_of_nonneg_right hm' hm₀))⟩
      exact heavy.singular hr (by omega) hj' hreg rfl h₁ h₂
    rw [show A = C₀*((r.surface:ℚ)/6) from if_neg hsp] at h'
    have heavy : Heavy B₀ P S j₀ s v₀ 6 C₀ r.surface :=
      ⟨hprime,hdim,fun z hu => hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,h'⟩
    exact heavy.singular hr (by omega) hj' hreg rfl h₁ h₂
  have he' := hc.discard (d:=2) hC (by decide) le_rfl hprime hdim hsep
    (hl.allowed hs hb hw) (a:=A) hcap
  exact cap_mono he' (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hent hm₀)

theorem Model.narrowIndex {j : Coord}
    (hm : Model B₀ R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n) (hR : ShortEq k R)
    (hvar : i₀ ∈ R.vars) (ha : active R i₀) (hi : i₀ < 3)
    (ht : T.Nonempty) (he : ∀ z ∈ T,eval (j₀ z) R = 0)
    (hs : Speeds B₀ 6 s v₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(u₀-i₀.val)+1 ≤ v₀)
    (hdeg : b₀ ≤ 229) (hij : i₀ < j) :
    (T.card:ℚ) ≤ ((stripFee s v₀:ℚ)/(6:ℚ)^2) * mixed B₀.a B₀.b b₀ u₀ 1 j.val := by
  have hn := hd.length
  have h₀ := frozen hj i₀
  have hl : Law R i₀ b₀ u₀ := ⟨hm.law.ordinary,hm.law.index,ha⟩
  have hc := hr.bounds.2.2.2.1
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hchar : b₀ < 2130706433 := by omega
  have hscene : B₀.Scene R T (freeze i₀ ∘ j₀) (fun _ => 1)
      (((stripFee s v₀:ℚ)/(6:ℚ)^2)) ((r.c+1:ℚ)/6) := by
    refine ⟨hm.prime,hm.room.toStandard,?_,?_,?_,?_,by have := stripFee_pos s v₀; positivity,by positivity⟩
    · intro z hz
      rw [thick_one,aeval_eq_eval,Function.comp_apply,kept_value (kept_iff.mpr ha),he _ hz]
    · simpa using card_pos.mpr ht
    · exact plane_strip hm h₀ hr hd hvar ha hi
        (by intro z _ i hi'; simp [freeze,hi'.not_ge]) hs hb hw hdeg hR
    simpa only [Nat.cast_ofNat] using h₀.curve hl hvar hchar hs hb hw hr (by omega) (by omega)
  have hf : MvPolynomial.X j ∈ B₀.frame E 1 j.val := by
    rw [B₀.mem_frame,hs.first,hs.second]
    exact ⟨WeightCap.var _,WeightCap.var _⟩
  have hout : MvPolynomial.X j ∉ Ideal.span {R} := by
    intro hmem
    obtain ⟨F,heq⟩ := Ideal.mem_span_singleton.mp hmem
    have hpd := congrArg (pderiv j) heq
    rw [pderiv_X_self,pderiv_mul,ha.silent hij,zero_mul,zero_add] at hpd
    exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hpd⟩)
  have hh := hm.portion_bound hscene hout hf
  simpa [freeze,hij.not_ge] using hh

end Census
end Aster71
end

section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

open Aster71.Census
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

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Aster71.Census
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

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Aster71.Census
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

structure Gate (a w b u r t z n m : ℕ) (s f κ ε τ σ : ℚ) : Prop where
  first : 33*(vRate u:ℚ) ≤ s
  second : 40*(b:ℚ) ≤ s+40
  pos : 0 < costH b u s
  cap : costM b u s b u ≤ κ
  horizontal : ((a+3:ℕ):ℚ)*20 ≤ τ*s
  vertical : ((w+3:ℕ):ℚ) ≤ τ*vRate u
  margin : 117790*costM b u s (a+3) (w+3)*τ*(density f n + κ/2) ≤ ε^2*f
  valid : Valid (costH b u s) (costM b u s b u) (costM b u s r t)
    (costM b u s (a+3) (w+3) + ε + z*costM b u s r t) (density f n)
    a m (occupancy a w b u r t z a) κ σ

namespace Gate

theorem blend (h₁ : Gate a w l u r t z n m s₁ f κ ε τ σ)
    (h₂ : Gate a w v u r t z n m s₂ f κ ε τ σ)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂) :
    Gate a w b u r t z n m s f κ ε τ σ := by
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
      (costM_blend hs hb he ..) (center_blend hs hb he ..) (occupancy_blend hp hq hs hb ..)⟩
  · rw [hb];ring
  · rw [he];linarith only [hs]
  · rw [he];ring
  rw [hm];ring

variable (h : Gate a w b u r t z n m s f κ ε τ σ)
include h

theorem gauge_for {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 229)
    (hl : 1 ≤ l) (hl' : l ≤ 229) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, Gauge B b u l s := by
  apply gauge hu (by omega) h.first _ hl (by omega) he
  rcases b with _|b
  · simp only [Nat.zero_sub,Nat.cast_zero,mul_zero]
    exact le_trans (by positivity) h.first
  have hh := h.second
  rw [Nat.add_sub_cancel]
  push_cast at hh
  linarith only [hh]

theorem fit (hg : Gauge B b u l s) (ht : 0 ≤ τ) (hε : 0 < ε) (hf : 0 < f) :
    Margin B b u l a w n f κ ε := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨hε,τ,ht,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have h₁ := mul_le_mul_of_nonneg_left h.horizontal hl.le
    have h₂ := congrArg (fun x => τ*x) hg.hor
    linarith only [h₁,h₂]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    exact h.vertical
  have hκ : 0 ≤ κ := le_trans (hg.mixed_eq b u ▸ charge_nonneg hg.toRoom l b u b u) h.cap
  have hd : 0 ≤ density f n + κ / 2 := add_nonneg (mul_nonneg (div_nonneg (by norm_num) hf.le) (Nat.cast_nonneg n)) (by linarith only [hκ])
  have hc := charge_nonneg hg.toRoom l b u (a+3) (w+3)
  have hm : 117790*charge B l b u (a+3) (w+3)*τ*(density f n + κ/2) ≤
      117790*charge B l b u (a+3) (w+3)*τ*(density f n + κ/2) := by
    have h0 : 0 ≤ charge B l b u (a+3) (w+3)*τ*(density f n + κ/2) := mul_nonneg (mul_nonneg hc ht) hd
    linarith only [h0]
  have hm' : 117790*charge B l b u (a+3) (w+3)*τ*(density f n + κ/2) ≤ ε^2*f := by
    rw [hg.mixed_eq]
    exact h.margin
  refine le_trans ?_ (hm.trans hm')
  exact mul_le_mul_of_nonneg_left (min_le_left _ _)
    (mul_nonneg (mul_nonneg (by norm_num) hc) ht)

end Gate

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Aster71.Census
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
  ∃ (B : Box Coord) (l m : ℕ) (s κ ε τ : ℚ),
    b ≤ m ∧ 0 < ε ∧ 0 ≤ τ ∧ Gauge B b u l s ∧ Gate a w b u r t z n m s f κ ε τ σ

theorem bracket {s₁ s₂ : ℕ} (hl : l ≤ b) (hv : b ≤ v) (hc : v ≤ 229) :
    ∃ (p q : ℚ) (i j : ℕ),0 ≤ p ∧ 0 ≤ q ∧ p+q=1 ∧ (b:ℚ)=p*l+q*v ∧
      1 ≤ i ∧ i ≤ 229 ∧ i*(p*s₁+q*s₂) = (j:ℚ) := by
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

theorem Licensed.between {s₁ s₂ : ℕ}
    (h₁ : Gate a w l u r t z n v (s₁:ℚ) f κ ε τ σ)
    (h₂ : Gate a w v u r t z n v (s₂:ℚ) f κ ε τ σ)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hu : 3 ≤ u) (hc : v ≤ 229) (hl : l ≤ b) (hv : b ≤ v) :
    Licensed a w b u r t z n f σ := by
  obtain ⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩ := bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
  have hh := Gate.blend h₁ h₂ hp hq hs hb rfl
  obtain ⟨B,l,hg⟩ := hh.gauge_for hu (hv.trans hc) hi hi' he
  exact ⟨B,l,_,_,_,_,_,hv,hε,hτ,hg,hh⟩

theorem origin_gauge (hu : 3 ≤ u) (hb : b ≤ 229) :
    ∃ B : Box Coord,∃ l,Gauge B b u l (originRate b u) := by
  have h₁ : 33*vRate u ≤ originRate b u := le_max_left ..
  have h₂ : 40*(b-1) ≤ originRate b u := le_max_right ..
  exact gauge (l:=1) hu (by omega) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    (by decide) (by decide) (j:=originRate b u) (by simp)

end Scalar7109.Layers
end
end
