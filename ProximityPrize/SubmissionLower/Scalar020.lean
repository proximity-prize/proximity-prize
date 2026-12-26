-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import ProximityPrize.SubmissionLower.Arc019
import ProximityPrize.SubmissionLower.PlaneCurve
import ProximityPrize.SubmissionLower.Slateord7_22
set_option linter.all false

set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71 Aster71.Layers

namespace Scalar7109.Layers
export Aster71.Layers (debit Stage roomAt strength charge charge_nonneg renormalize vRate sRate originRate costH costM Gauge gauge Tested Margin center density row occupancy powers gross premium basic premium_pos)
end Scalar7109.Layers

section

noncomputable section
namespace Scalar7109.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {N : ℕ} {h k c Z₀ d : ℚ}

def bill (h k c Z₀ d : ℚ) (N e : ℕ) :=
  ∑ i ∈ range N,row h k c Z₀ d N e i

def sheets (B : Box Coord) (l b u a w r t z : ℕ) (ε f : ℚ) (X₀ N e : ℕ) :=
  bill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t z ε) (density f X₀) N e

theorem triangle_bound (h k c Z₀ d : ℚ) (N : ℕ) (S : Finset J) (e : J → ℕ) :
    (∑ j ∈ range N, ∑ i ∈ range (j+1), ∑ x ∈ S,cell h k c Z₀ d (e x) i (j+1)) ≤
      ∑ x ∈ S,bill h k c Z₀ d N (e x) := by
  refine (triangle (fun i j => ∑ x ∈ S,cell h k c Z₀ d (e x) i j)
    (fun i j => sum_nonneg fun _ _ => cell_pos ..) N).trans_eq ?_
  unfold bill row
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_comm)

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

theorem bill_centered (he : 1 ≤ e) (hc : 0 ≤ c) (hd : 0 < d)
    (hh : 0 < h) (hk : 0 < k+c) (z : ℚ) (N : ℕ) :
    bill h k c z d N e ≤
      ((e:ℚ)-1)*premium h z (k+c) N + basic h z (k+c) (c+d) N * (c+d)/(c+e*d) := by
  have hq : 0 < c+e*d := by positivity
  refine (sum_le_sum (s:=range N) (fun i _ => row_centered he hc hd h k z N i)).trans_eq ?_
  simp only [sum_add_distrib,←sum_div,mul_assoc ((e:ℚ)-1),←mul_sum]
  rw [moment hk]
  unfold basic gross premium
  rw [show (∑ i ∈ range N,fourth (z-(c+d)/2-i*(k+c)))=powers (z-(c+d)/2) (k+c) N 4 from rfl]
  generalize powers z (k+c) N 3 = x₁
  generalize powers z (k+c) N 4 = x₂
  generalize powers (z-(c+d)/2) (k+c) N 4 = x₃
  have hq' : 0 < c+d := by positivity
  field_simp

theorem bill_split (he : 1 ≤ e) (hc : 0 < c) (hd : 0 < d)
    (hh : 0 < h) (k z : ℚ) (N : ℕ) :
    bill h k c z d N e ≤
      gross h z (k+c) N / c - e*d*gross h z (k+e*c) N/(c*(c+e*d)) := by
  have hq : 0 < c+e*d := by positivity
  refine (sum_le_sum (s:=range N) (fun i _ => row_split he hc hd hh k z N i)).trans_eq ?_
  rw [sum_sub_distrib,←sum_div,←sum_div,←mul_sum]
  unfold gross
  rw [show (∑ i ∈ range N,fourth (z-i*(k+c)))=powers z (k+c) N 4 from rfl,
      show (∑ i ∈ range N,fourth (z-i*(k+e*c)))=powers z (k+e*c) N 4 from rfl]
  generalize powers z (k+c) N 4 = x₁
  generalize powers z (k+e*c) N 4 = x₂
  field_simp

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

def Bound (h k c z d : ℚ) (N m : ℕ) (a t : ℚ) :=
  0 ≤ t ∧ ∀ e : ℕ,1 ≤ e → e ≤ m → bill h k c z d N e ≤ a+((e:ℚ)-1)*e*t

theorem centered_bound (hc : 0 ≤ c) (hd : 0 < d) (hh : 0 < h) (hk : 0 < k+c)
    (ht : 0 ≤ t)
    (hp : premium h z (k+c) N ≤ t ∨
      (premium h z (k+c) N)^2*(c+d) ≤ 4*basic h z (k+c) (c+d) N*t*d) (m : ℕ) :
    Bound h k c z d N m (basic h z (k+c) (c+d) N) t := by
  refine ⟨ht,fun e he _ => ?_⟩
  exact (bill_centered he hc hd hh hk z N).trans (excess_bound hc hd
    (by exact_mod_cast he) ht (div_nonneg (gross_pos ..) (by positivity)) hp)

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

theorem split_bound {l : ℕ} (hc : 0 < c) (hd : 0 < d) (hh : 0 < h)
    (hm : 2 ≤ m) (ht : 0 ≤ t)
    (hs : ∀ e : ℕ,2 ≤ e → e < m →
      d*(gross h z (k+c) N/(c+d)-e*gross h z (k+e*c) N/(c+e*d)) ≤ t*c*e*((e:ℚ)-1))
    (hb : m ≤ l →
      d*(gross h z (k+c) N-gross h z (k+m*c) N) ≤ t*c*(c+d)*m*((m:ℚ)-1)) :
    Bound h k c z d N l (gross h z (k+c) N/(c+d)) t := by
  refine ⟨ht,fun e he hl => (bill_split he hc hd hh k z N).trans
    (split_price hc hd (by exact_mod_cast he) ?_)⟩
  rcases lt_or_ge e m with hem|hem
  · by_cases he' : 2 ≤ e
    · exact hs e he' hem
    have he' : e = 1 := by omega
    simp [he']
  exact gross_tail hc hd (by exact_mod_cast (show 1 < m from hm))
    (by exact_mod_cast hem) ht (hb (hem.trans hl))

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

variable {A κ σ : ℚ}

def Valid (h k c z d : ℚ) (N m : ℕ) (A κ σ : ℚ) : Prop :=
  ∀ {J : Type} (S : Finset J) (w : J → ℕ), S.Nonempty →
    (∀ x ∈ S,1 ≤ w x ∧ w x ≤ m) →
    d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ →
    (S.card:ℚ)*A + (∑ x ∈ S,bill h k c z d N (w x)) < (S.card:ℚ)*σ

theorem Bound.valid (hb : Bound h k c z d N m a t)
    (hd : 0 < d) (ht : A+a+κ*t/d < σ) :
    Valid h k c z d N m A κ σ := by
  intro J S w hS hw hbudget
  have hl := sum_le_sum (s:=S) (fun x hx => hb.2 _ (hw x hx).1 (hw x hx).2)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at hl
  have h₀ : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hu := mul_le_mul_of_nonneg_right hbudget hb.1
  have h₁ : (∑ x ∈ S,((w x:ℚ)-1)*w x)*t ≤ S.card*(κ*t/d) := by
    rw [←mul_div_assoc,le_div_iff₀ hd]
    linarith only [hu]
  linarith only [hl,h₁,mul_lt_mul_of_pos_left ht h₀]

theorem strict_blend (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hr : r < z) (ht : t < z) : p*r+q*t < z := by
  have he := congrArg (fun y => y*z) hs
  rcases hp.eq_or_lt with hh|hh
  · subst p
    simp only [zero_add] at hs
    simpa [hs] using ht
  linarith only [he,mul_lt_mul_of_pos_left hr hh,mul_le_mul_of_nonneg_left ht.le hq]

variable {h₁ k₁ c₁ z₁ A₁ h₂ k₂ c₂ z₂ A₂ : ℚ}

theorem bill_blend (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hh : 0 < h) (ha : 0 < h₁) (hb : 0 < h₂)
    (eh : h = p*h₁+q*h₂) (ek : k = p*k₁+q*k₂)
    (ec : c = p*c₁+q*c₂) (ez : z = p*z₁+q*z₂)
    (d : ℚ) (N e : ℕ) :
    bill h k c z d N e ≤ p*bill h₁ k₁ c₁ z₁ d N e + q*bill h₂ k₂ c₂ z₂ d N e := by
  unfold bill row cell
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => scaled_chord hp hq hh ha hb eh ?_
  rw [ez,ek,ec]
  linarith only [congrArg (fun y => y*d*debt (i+j+1) i e) hs]

theorem Valid.blend (h₀ : Valid h₁ k₁ c₁ z₁ d N m A₁ κ σ)
    (h₃ : Valid h₂ k₂ c₂ z₂ d N m A₂ κ σ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hh : 0 < h) (ha : 0 < h₁) (hb : 0 < h₂)
    (eh : h = p*h₁+q*h₂) (ek : k = p*k₁+q*k₂)
    (ec : c = p*c₁+q*c₂) (ez : z = p*z₁+q*z₂)
    (eA : A ≤ p*A₁+q*A₂) :
    Valid h k c z d N m A κ σ := by
  intro J S w hS hw hbudget
  have h₄ := sum_le_sum (s:=S) (fun x _ => bill_blend hp hq hs hh ha hb eh ek ec ez d N (w x))
  rw [sum_add_distrib,←mul_sum,←mul_sum] at h₄
  have h₅ := strict_blend hp hq hs (h₀ S w hS hw hbudget) (h₃ S w hS hw hbudget)
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_left eA (Nat.cast_nonneg S.card)]

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {P : ℕ → MvPolynomial Coord E → Prop} {N l : ℕ} {f κ ε σ : ℚ}

structure Supply (T : Finset J) (y : J → Coord → E) (a w N : ℕ)
    (P : ℕ → MvPolynomial Coord E → Prop) (σ : ℚ) where
  spaces : ℕ → Submodule E (MvPolynomial Coord E)
  proper : ∀ j < N,Stage T y a w (j+1) (spaces j)
  rows : ∀ j < N,spaces j ≤ Submodule.span E {F | P (j+1) F}
  lower : σ ≤ ((∑ j ∈ range N,finrank E (spaces j):ℕ):ℚ)

namespace Supply
variable (h : Supply T y a w N P σ)
include h

theorem extra (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hc : IsRelPrime D H)
    (hs : (occupancy a w b u r t z N:ℚ) < σ) :
    ∃ j < N, ∃ F,P (j+1) F ∧ ¬H^(j+1) ∣ F := by
  by_contra! ht
  have hh (j) (hj : j < N) : ∀ F ∈ h.spaces j,H^(j+1) ∣ F := by
    have hm : Submodule.span E {F | P (j+1) F} ≤
        (Ideal.span {H^(j+1)}).restrictScalars E :=
      Submodule.span_le.mpr (fun F hF => Ideal.mem_span_singleton.mpr (ht j hj F hF))
    exact fun F hF => Ideal.mem_span_singleton.mp (hm (h.rows j hj hF))
  apply hs.not_ge
  refine h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj => ?_))
  exact (h.proper j (mem_range.mp hj)).forced hp hH hc (hh _ (mem_range.mp hj))

theorem layer [Infinite E]
    (hd : Tested B H b u l S y e f κ)
    (hp : Prior D T y a w r t z) (hS : S ⊆ T) (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hm : Margin B b u l a w S.card f κ ε)
    (hh : 0 < strength B l b u) (hj : j < N) :
    (S.card:ℚ)*finrank E (h.spaces j) ≤
      (S.card:ℚ)*roomAt a w b u r t z (j+1) +
      ∑ i ∈ range (j+1), ∑ x ∈ S,
        cell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
          (center B l b u a w r t z ε) (density f S.card) (e x) i (j+1) := by
  have hH : TypeCap H b u := by
    have h₁ := hd.model.degree
    have h₂ := hd.model.index
    rw [hd.model.room.first,one_weight] at h₁
    rw [hd.model.room.second] at h₂
    exact ⟨hd.model.prime,h₁,h₂⟩
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((h.proper j hj).rank hp hH))
    (Nat.cast_nonneg S.card : (0:ℚ) ≤ _)).trans ?_
  rw [Nat.cast_add,Nat.cast_sum,mul_add,mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun i _ =>
    hd.average_bound hm hp (h.proper j hj) hS hD hh i)

theorem account [Infinite E]
    (hd : Tested B H b u l S y e f κ)
    (hp : Prior D T y a w r t z) (hS : S ⊆ T) (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hm : Margin B b u l a w S.card f κ ε)
    (hh : 0 < strength B l b u) :
    (S.card:ℚ)*σ ≤ (S.card:ℚ)*occupancy a w b u r t z N +
      ∑ x ∈ S,sheets B l b u a w r t z ε f S.card N (e x) := by
  have h₀ := sum_le_sum (s:=range N) fun j hj =>
    h.layer hd hp hS hD hm hh (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←Nat.cast_sum,←Nat.cast_sum] at h₀
  exact (mul_le_mul_of_nonneg_left h.lower (Nat.cast_nonneg _)).trans
    (h₀.trans (add_le_add le_rfl (triangle_bound ..)))

end Supply
end Scalar7109.Layers
end
end

noncomputable section
namespace Aster71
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

theorem Trace.scalar_rate [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 2 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 438) (hprice : 79400 ≤ Trace.pulse v₀)
    (hp : G.IsPrime) (hd : dim G = 2) (htop : MvPolynomial.X 3 ∈ G)
    (ht : Tangent ((planeMotion d R).differential d) G)
    (h₁ : (planeMotion d R).Small B₀.S s) (h₂ : (planeMotion d R).Small B₀.T v₀)
    (hreg : ∀ z ∈ T, (planeMotion d R).Regular d (j₀ z))
    (hR : R ∈ G) (hpR : Prime R) (hdeg : R.totalDegree ≤ 220)
    (hRk : ShortEq k R) (hact : active R 2) (hneq : ∀ z ∈ T, eval (j₀ z) (pderiv 2 R) ≠ 0)
    (hcheck : (planeMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G) :
    RateCap (B₀.chart E) G T j₀ (fun _ => 1) 1 ((Trace.pulse v₀)/(l:ℚ)) := by
  have ho : MvPolynomial.X 3 ∉ Ideal.span {R} := Census.outside hpR (hact.silent (by decide))
  have hg : affineDegree G ≤ 1800000 := by
    refine (Trace.joint_degree hd hpR hR ho htop).trans ?_
    rw [totalDegree_X,Nat.cast_one,mul_one]
    exact_mod_cast (show R.totalDegree ≤ 1800000 by omega)
  intro D hle hprime hdim
  let U₁ := incident D T j₀
  have hY : U₁ ⊆ T := incident_sub
  have hj := hjet.sub hY (le_refl 2)
  rw [←load_incident]
  by_contra hex
  have h : Trace B₀ D U₁ j₀ l s v₀ (Trace.pulse v₀) :=
    ⟨hprime,hdim,he,hj.inj,fun z hz => (mem_incident.mp hz).2,by simpa using hex⟩
  have hy : U₁.Nonempty := by
    by_contra! hh
    exact hex (load_unit hdim (by change (U₁.card:ℚ) ≤ _;rw [hh,card_empty,Nat.cast_zero];positivity))
  obtain ⟨y,hy⟩ := hy
  have hrd : pderiv 2 R ∉ D := fun h' => hneq y (hY hy)
    (by rw [←aeval_eq_eval];exact h.sites y hy _ h')
  have hreg' := fun z hz => hreg z (hY hz)
  have hpd : pderiv 3 (MvPolynomial.X (R:=E) 3 : MvPolynomial Coord E) ∉ G := by
    rw [pderiv_X_self]
    exact hp.one_notMem
  obtain ⟨hc,hc'⟩ := h.wide_long hj rfl hreg' h₁ h₂ hr (by omega) hr.ceiling hs (by omega) hs' hl hp hd hg hle
    ht MvPolynomial.prime_X htop (by simp) (by simp) htop hpd hcheck
  have hx : Trace B₀ D U₁ j₀ l s v₀ 79000 := by
    refine ⟨h.prime,h.dim_eq,h.speeds,h.inj,h.sites,fun h₀ => h.excess ?_⟩
    refine cap_mono h₀ (fun _ => le_rfl) ?_
    refine mul_le_mul_of_nonneg_right ?_ (coeff_nonneg hdim.le)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 79000 ≤ Trace.pulse v₀ from le_trans (by decide) hprice)
  refine hx.plane_closed hj (hle htop) (hle hR) hrd hreg' h₂ hc' hc
    ⟨R,hle hR,hact,fun z hz => hneq _ (hY hz)⟩ hι hd' hchar hr hn hn'
    he.index hl h3 he.second (by intro i;rwa [he.first,mul_one]) he.vertical hRk ?_
  intro J hjp hjd hgen hcheck'
  have hju := hgen _ (hle hR) hRk
  have hjv := hgen _ (hle htop) (Plane.short_top k)
  have hjdim := prime_second hpR hju ho hjv
  by_contra! hdim'
  have hj2 : dim J = 2 := by omega
  have hjg : J ≤ G := by
    intro F hF
    obtain ⟨n',q,hq₂,he⟩ := Trace.clear_top (A:=1) (Z₀:=0) (by simp [active]) (by simp [active]) F
    have hshift (I : Ideal (MvPolynomial Coord E)) (hI : MvPolynomial.X 3 ∈ I) : q-F ∈ I := by
      apply Ideal.Quotient.eq.mp
      simpa using he I (by simpa using hI)
    have hm := Plane.divisible hjp hj2 hjv hpR hju hact (show q ∈ J from by
      simpa using J.add_mem (hshift J hjv) hF) hq₂
    have hqg : q ∈ G := (Ideal.span_singleton_le_iff_mem _).mpr hR hm
    simpa using G.sub_mem hqg (hshift G htop)
  exact hcheck (hjg hcheck')

end Aster71
end
