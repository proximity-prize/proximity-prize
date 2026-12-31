import ProximityPrize.SubmissionLower.P16Arc013
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import ProximityPrize.SubmissionLower.P16Slateord7_8
import ProximityPrize.SubmissionLower.P16SurfaceElim

set_option linter.all false
set_option Elab.async false

section UnitArc015
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterGraphBoard71 -/
section
/-! Two- and three-dimensional prices for the regular graph. -/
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

namespace Graph
open MvPolynomial

def price (r : Rate) (m : ℕ) :=
  if m = 2 then ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)*((↑(max 64000 r.surface : ℕ):ℚ)/2)
  else ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^m

theorem price_ge (hr : r.Valid b.d) (m : ℕ) : 95000/2*(64000/2:ℚ)^m ≤ price r m := by
  have hc : (95000:ℚ) ≤ r.c := by exact_mod_cast hr.bounds.2.2.2.1
  have hg : (64000:ℚ) ≤ r.graph := by exact_mod_cast hr.bounds.2.2.2.2.2.2.1
  unfold price
  split
  · rename_i he
    rw [he,pow_two,←mul_assoc]
    have hs : (64000:ℚ) ≤ ↑(max 64000 r.surface : ℕ) := by exact_mod_cast le_max_left _ _
    gcongr <;> first | assumption | linarith
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    (by positivity) (by positivity)

theorem one_le_price (hr : r.Valid b.d) (m : ℕ) : 1 ≤ price r m :=
  le_trans (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by norm_num))) (price_ge hr m)

structure Board (k : Type) [Field k] [Algebra (Polynomial k) E]
    {f : Family} (b : f.Basis) (ι : K →+* E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (T : Finset K) (n : ℕ) (r : Rate) (G : Graph E)
    (B : Box Coord) (s v : ℕ) (R : MvPolynomial Coord E) : Prop where
  physical : PhysicalBase k d ι n
  jet : JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
  rate : r.Valid b.d
  bounds : G.Bounded s v
  deg : s ≤ 18
  index : v ≤ 4
  horiz : B.S = four s
  vert : B.T = three v
  left : 2*s ≤ B.a
  right : 2*v ≤ B.b
  regular : ∀ z ∈ T,(G.motion d).Regular d (j z)
  sites : ∀ z ∈ T,j z ∈ zeroLocus E (Ideal.span {R})
  prime : G.Component R
  short : ShortEq k G.law

namespace Board
variable (h : Board k b ι d j₀ T n r G B₀ s v₀ R)
include h

theorem first : (G.motion d).Small B₀.S s := by rw [h.horiz];exact h.bounds.ordinary d
theorem second : (G.motion d).Small B₀.T v₀ := by rw [h.vert];exact h.bounds.index d
theorem length : 2*r.x ≤ n := by
  have hn := h.physical.length
  have hx := h.rate.bounds.2.2.1
  omega

theorem curve :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 1 ((r.c+1:ℚ)/2) := by
  have hJ := h.jet
  have H := (G.motion d).onCurve h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
    hJ.inside hJ.inj (by decide : 0<2) h.first h.second h.left h.right
  have hh := h.rate.bounds
  have ht := h.physical.length
  have hv : Set.InjOn (fun z => eval (j₀ z) ((G.motion d).flow d 0)) (T : Set K) :=
    by simpa only [Motion.flow,eval_X,motion] using hJ.values
  have hr := H.all (I:=Ideal.span {R}) h.rate (by omega) (by omega) hv
  refine hr.mono ?_
  push_cast
  linarith

theorem singular {U : Finset K} (hu : U ⊆ T)
    (hD : Ideal.span {R} ≤ D) (hp : D.IsPrime) (hd : dim D = m+1)
    (hh : m=1 ∨ m=2) (ht : 1 < U.card)
    (hs : ∀ z ∈ U,j₀ z ∈ zeroLocus E D)
    (htan : Tangent ((G.motion d).differential d) D)
    (hch : (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ D)
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ D →
      G.eqn ∈ I → (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1) :
    Cap (load D U j₀ (fun _ => 1)) (m+1) (price r m*coeff (B₀.chart E) D (m+1)) := by
  have hG := hD (Ideal.mem_span_singleton.mpr h.prime.factor)
  have hJ := h.jet.sub hu (le_refl 2)
  have hr (z : K) (hz : z ∈ U) := h.regular z (hu hz)
  have hv : (G.motion d).differential d (G.motion d).D-
      (G.motion d).D*(G.motion d).R ∈ D := by
    rw [G.diff_denom,sub_right_comm,sub_self,zero_sub]
    exact D.neg_mem hG
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := hJ.assemble (M:=G.motion d) rfl hr h.rate h.length hp ht hs htan hv hch
  exact graph_load h.physical g hJ hr h.rate h.bounds h.index h.horiz h.vert h.left h.right
    hG h.short hs hcut hd hh (price_ge h.rate m)

theorem surface [CharP E 2130706433]
    (hf : (G.motion d).check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R}) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (price r 1) := by
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hs (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  by_cases ht : U.card ≤ 1
  · exact load_unit hd (le_trans (by exact_mod_cast ht) (one_le_price h.rate 1))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<U.card by omega)
  have hA : G.A ∉ D := by
    intro hA
    have he := hs z hz _ hA
    rw [aeval_eq_eval] at he
    exact (h.regular z (hu hz)).unit he
  have hG := hD (Ideal.mem_span_singleton.mpr h.prime.factor)
  by_contra hh
  have hb : Heavy B₀ D U j₀ s v₀ 2 ((r.c+1:ℚ)/2) r.graph := by
    refine ⟨hp,hd,hs,by decide,h.left,h.right,by positivity,(h.curve.restrict hD).sub hu,?_⟩
    simpa [price,U] using hh
  obtain ⟨htan,hch⟩ := h.bounds.test h.horiz h.vert h.deg (p:=2130706433) (by decide)
    hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz => h.regular z (hu hz)) hG hA
    ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
  apply hh
  apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
  intro I hi hi' hg hF
  exact prime_second h.prime.prime (h.prime.minimal I hi (fun e => hA (hi' e)) hg) hf hF

end Board
end Graph
end Pine71
end
end

/- AsterGraphScale71 -/
section
namespace Pine71.Graph

theorem price_max {d : ℕ} {r : Rate} (hr : r.Valid d) :
    price r 2 ≤ 569560000000000/8 := by
  have hh : (r.c+1:ℚ)*r.graph*↑(max 64000 r.surface : ℕ) ≤ 569560000000000 := by
    exact_mod_cast hr.charges.2.2.2.1
  simp only [price,if_true]
  linarith only [hh]

end Pine71.Graph
end

/- AsterGraphLimit71 -/
section
/-! A global sample bound for a linear regular graph. The remaining
coefficient is the ordinary Hilbert coefficient in the doubled tile. -/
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

namespace Graph
open MvPolynomial

namespace Board
variable (h : Board k b ι d j₀ T n r G B₀ s v₀ R)
include h

theorem dim_eq : dim (Ideal.span {R}) = 3 := by
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
    (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hd
  exact Nat.succ.inj hd

theorem volume [CharP E 2130706433] :
    Cap (load (Ideal.span {R}) T j₀ (fun _ => 1)) 3
      (price r 2 * coeff (B₀.chart E) (Ideal.span {R}) 3) := by
  have hp := Ideal.isPrime_span_singleton_of_prime h.prime.prime
  by_cases ht : T.card ≤ 1
  · exact load_unit h.dim_eq (le_trans (by exact_mod_cast ht) (one_le_price h.rate 2))
  by_cases hf : (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ Ideal.span {R}
  · apply h.singular (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
      (by omega) h.sites (h.prime.fixed d) hf
    intro I hi _ he _
    have hh : G.eqn ≠ 0 := by
      intro hh
      apply h.prime.unit
      rw [←G.pd_eqn,hh,map_zero];exact Ideal.zero_mem _
    exact prime_first hi hh he
  have hh := h.surface hf
  obtain ⟨hd,hx,_⟩ := h.rate.bounds
  have h' : b.d ≤ r.x := hd.trans (le_trans (by decide) hx)
  have hfee : Tariff B₀ s v₀ ((G.motion d).check d b ι (ν Polynomial.X) n r.x) (r.wt b.d) :=
    ⟨h.first.check _ _ _ _ h' h.length,h.second.check _ _ _ _ h' h.length⟩
  have hw : 18837 < r.x := by omega
  have hc := h.rate.charges.1.le.trans (Nat.mul_le_mul_right _ (le_max_right 64000 r.surface))
  generalize hδ : (18837:ℕ) = δ₁ at hw hc
  have hcheck := h.jet.check h.regular rfl b hδ hw.le h.length
  have hs : price r 1 * ((r.wt b.d:ℚ)/2) ≤ ↑(r.x-δ₁:ℕ)*price r 2 := by
    have h₀ : price r 2 = price r 1 * ((↑(max 64000 r.surface : ℕ):ℚ)/2) := by norm_num [price]
    rw [h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
    apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_price h.rate 1))
    rw [←mul_div_assoc,←Nat.cast_mul]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw [mul_comm];omega))
      (by norm_num)
  exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (one_le_price h.rate 1)) (by decide)
    le_rfl hp h.dim_eq hf (hfee.allowed (by decide : 0<2) h.left h.right)
    (fun z hz => Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs

theorem count [CharP E 2130706433] :
    (T.card:ℚ) ≤ 569560000000000/8 * coeff (B₀.chart E) (Ideal.span {R}) 3 * 6 := by
  apply le_trans (cap_points (d:=3) (by simp) h.sites h.volume)
  rw [show Nat.factorial 3 = 6 by decide,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (price_max h.rate) (coeff_nonneg h.dim_eq.le)) (by norm_num)

end Board
end Graph
end Pine71
end
end

/- AsterView71 -/
section
/-! Degree boxes before and after passing to the quotient of a
polynomial ring. The two caps may be translated independently. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Fintype σ] {P I : Ideal (MvPolynomial σ E)}
  {a b c d e n m l : ℕ} {F G H : MvPolynomial σ E}
  {u v : MvPolynomial σ E ⧸ P}
  {V : Submodule E (MvPolynomial σ E)}
  {U D : Submodule E (MvPolynomial σ E ⧸ P)}

namespace Box
variable (B : Box σ)

def region (a b : ℕ) : Set (σ →₀ ℕ) :=
  {x | Finsupp.weight B.S x ≤ a ∧ Finsupp.weight B.T x ≤ b}

def frame (E : Type) [Field E] (a b : ℕ) :=
  restrictSupport E (B.region a b)

def view (P : Ideal (MvPolynomial σ E)) (a b : ℕ) :=
  (B.frame E a b).map (Ideal.Quotient.mkₐ E P).toLinearMap

def size (P : Ideal (MvPolynomial σ E)) (a b : ℕ) := finrank E (B.view P a b)

theorem mem_frame : F ∈ B.frame E a b ↔ WeightCap B.S a F ∧ WeightCap B.T b F := by
  rw [frame,mem_restrictSupport_iff]
  exact ⟨fun h => ⟨fun _ hx => (h hx).1,fun _ hx => (h hx).2⟩,
    fun h x hx => ⟨h.1 _ hx,h.2 _ hx⟩⟩

theorem mem_view : u ∈ B.view P a b ↔ ∃ F ∈ B.frame E a b, Ideal.Quotient.mk P F = u := Iff.rfl

theorem frame_mono (ha : a ≤ c) (hb : b ≤ d) : B.frame E a b ≤ B.frame E c d :=
  restrictSupport_mono E (fun _ h => ⟨h.1.trans ha,h.2.trans hb⟩)

theorem view_mono (ha : a ≤ c) (hb : b ≤ d) : B.view P a b ≤ B.view P c d :=
  Submodule.map_mono (B.frame_mono ha hb)

theorem frame_mul (hf : F ∈ B.frame E a b) (hg : G ∈ B.frame E c d) :
    F*G ∈ B.frame E (a+c) (b+d) := by
  obtain ⟨h₁,h₂⟩ := (B.mem_frame).mp hf
  obtain ⟨h₃,h₄⟩ := (B.mem_frame).mp hg
  exact (B.mem_frame).mpr ⟨h₁.mul h₃,h₂.mul h₄⟩

theorem view_mul (hu : u ∈ B.view P a b) (hv : v ∈ B.view P c d) :
    u*v ∈ B.view P (a+c) (b+d) := by
  obtain ⟨F,hF,rfl⟩ := (B.mem_view).mp hu
  obtain ⟨G,hG,rfl⟩ := (B.mem_view).mp hv
  exact B.mem_view.mpr ⟨_,B.frame_mul hF hG,map_mul _ _ _⟩

theorem degree_region {x : σ →₀ ℕ} (h : x ∈ B.region a b) : x.degree ≤ a := by
  rw [Finsupp.degree_eq_weight_one]
  refine le_trans ?_ h.1
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (B.positive i)

instance finite_region : Fintype (B.region a b) := Set.Finite.fintype
  ((Finsupp.finite_of_degree_le a).subset (fun _ h => B.degree_region h))

def count (a b : ℕ) := Fintype.card (B.region a b)

instance frame_finite : FiniteDimensional E (B.frame E a b) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

instance view_finite : FiniteDimensional E (B.view P a b) := by
  rw [view]
  infer_instance

theorem frame_rank (E : Type) [Field E] (a b : ℕ) :
    finrank E (B.frame E a b) = B.count a b :=
  finrank_eq_card_basis (basisRestrictSupport E _)

theorem one_frame (E : Type) [Field E] (a b : ℕ) : (1:MvPolynomial σ E) ∈ B.frame E a b :=
  B.mem_frame.mpr ⟨WeightCap.one.mono (Nat.zero_le _),WeightCap.one.mono (Nat.zero_le _)⟩

theorem one_view (P : Ideal (MvPolynomial σ E)) (a b : ℕ) :
    (1:MvPolynomial σ E ⧸ P) ∈ B.view P a b :=
  B.mem_view.mpr ⟨_,B.one_frame E a b,map_one _⟩

private theorem module_pos (E W : Type) [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] [Nontrivial W] : 0 < Module.finrank E W := Module.finrank_pos

theorem size_pos (hp : P.IsPrime) (a b : ℕ) : 0 < B.size P a b := by
  let _ := hp
  let _ : Nontrivial (B.view P a b) := ⟨⟨⟨1,B.one_view _ _ _⟩,0,
    fun e => one_ne_zero (congrArg Subtype.val e)⟩⟩
  exact module_pos E _

end Box
end Pine71
end
end

/- AsterCensus71 -/
section
/-! A common nested-sum description for the scalar and graph
boxes. It can also count independent constraints over a point. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

abbrev chain (p q a b : ℕ) :=
  Σ r : Fin (b/q+1), Σ k : Fin ((b-q*r.val)/2+1),
    Σ j : Fin (b-q*r.val-2*k.val+1), Fin (a+1-(p*r.val+k.val+j.val))

def read (hS : B.S = four p) (hT : B.T = three q) (hq : 0 < q)
    (x : B.region a b) : chain p q a b := by
  have h := x.property
  change Finsupp.weight B.S x.val ≤ a ∧ Finsupp.weight B.T x.val ≤ b at h
  rw [hS,hT,four_fee,three_fee] at h
  have hr : x.val 3 ≤ b/q := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm];omega)
  exact ⟨⟨x.val 3,by omega⟩,⟨x.val 2,by dsimp only;omega⟩,
    ⟨x.val 1,by dsimp only;omega⟩,⟨x.val 0,by dsimp only;omega⟩⟩

def make (hS : B.S = four p) (hT : B.T = three q) (hq : 0 < q)
    (y : chain p q a b) : B.region a b := by
  obtain ⟨r,k,j,i⟩ := y
  refine ⟨vec i.val j.val k.val r.val,?_⟩
  change Finsupp.weight B.S _ ≤ a ∧ Finsupp.weight B.T _ ≤ b
  rw [hS,hT,four_fee,three_fee]
  change i.val+j.val+k.val+p*r.val ≤ a ∧ j.val+2*k.val+q*r.val ≤ b
  have hr := (Nat.le_div_iff_mul_le hq).mp (Nat.le_of_lt_succ r.isLt)
  rw [mul_comm] at hr
  omega

def chainEquiv (hS : B.S = four p) (hT : B.T = three q) (hq : 0 < q) (a b : ℕ) :
    B.region a b ≃ chain p q a b where
  toFun := read hS hT hq
  invFun := make hS hT hq
  left_inv := by
    intro x
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv := by rintro ⟨r,k,j,i⟩;rfl

def weights {M : Type} [AddCommMonoid M] (p q a b : ℕ) (f : Vec → M) :=
  ∑ r ∈ range (b/q+1), ∑ k ∈ range ((b-q*r)/2+1),
    ∑ j ∈ range (b-q*r-2*k+1), ∑ i ∈ range (a+1-(p*r+k+j)), f (vec i j k r)

theorem region_sum {M : Type} [AddCommMonoid M]
    (hS : B.S = four p) (hT : B.T = three q) (hq : 0 < q)
    (a b : ℕ) (f : Vec → M) :
    (∑ x : B.region a b, f x.val) = weights p q a b f := by
  rw [←Equiv.sum_comp (chainEquiv hS hT hq a b).symm]
  simp only [chain,Fintype.sum_sigma]
  unfold weights
  rw [←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun r _ => ?_
  rw [←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [←Fin.sum_univ_eq_sum_range]
  rfl

def raw (p q a b : ℕ) :=
  ∑ r ∈ range (b/q+1), ∑ k ∈ range ((b-q*r)/2+1),
    ∑ j ∈ range (b-q*r-2*k+1), (a+1-(p*r+k+j))

theorem count_raw (hS : B.S = four p) (hT : B.T = three q) (hq : 0 < q)
    (a b : ℕ) : B.count a b = raw p q a b := by
  simpa only [weights,raw,sum_const,card_range,card_univ,smul_eq_mul,mul_one,Box.count]
    using region_sum hS hT hq a b (fun _ => (1:ℕ))

end Pine71.Census
end
end

/- AsterCensusStep71 -/
section
/-! Peel off one horizontal layer of a box and one diagonal
layer of a slice. Both reductions also hold at the truncated endpoints. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def line (a b : ℕ) := ∑ j ∈ range (b+1), (a+1-j)

def slice (a b : ℕ) := ∑ k ∈ range (b/2+1), ∑ j ∈ range (b-2*k+1), (a+1-(k+j))

theorem raw_start (h : b < q) (p a : ℕ) : raw p q a b = slice a b := by
  simp [raw,slice,Nat.div_eq_of_lt h]

theorem raw_step (hq : 0 < q) (p a b : ℕ) :
    raw p q (a+p) (b+q) = slice (a+p) (b+q) + raw p q a b := by
  unfold raw
  rw [show (b+q)/q+1=b/q+1+1 by rw [Nat.add_div_right _ hq],sum_range_succ',add_comm]
  simp only [Nat.mul_succ,Nat.add_sub_add_right,mul_zero,Nat.sub_zero,zero_add]
  congr 1
  refine sum_congr rfl fun r _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  omega

theorem slice_start (h : b < 2) (a : ℕ) : slice a b = line a b := by
  simp [slice,line,Nat.div_eq_of_lt h]

theorem slice_step (a b : ℕ) :
    slice (a+1) (b+2) = line (a+1) (b+2) + slice a b := by
  unfold slice
  rw [show (b+2)/2+1=b/2+1+1 by omega,sum_range_succ',add_comm]
  simp only [Nat.mul_succ,Nat.add_sub_add_right,mul_zero,Nat.sub_zero,zero_add]
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  omega

theorem line_eq (h : b ≤ a) :
    (line a b : ℚ) = ((b:ℚ)+1)*(a+1-(b:ℚ)/2) := by
  have he : line a b + ∑ j ∈ range (b+1), j = (b+1)*(a+1) := by
    unfold line
    rw [←sum_add_distrib]
    conv_rhs => rw [←card_range (b+1),←smul_eq_mul,←sum_const]
    exact sum_congr rfl (fun j hj => Nat.sub_add_cancel (by rw [mem_range] at hj;omega))
  have he' : (∑ j ∈ range (b+1), j)*2 = (b+1)*b := by rw [sum_range_id_mul_two,Nat.add_sub_cancel]
  have h₀ := congrArg (fun x : ℕ => (x:ℚ)) he
  have h₁ := congrArg (fun x : ℕ => (x:ℚ)) he'
  push_cast at h₀ h₁
  linarith only [h₀,h₁]

end Pine71.Census
end
end

/- AsterSliceForm71 -/
section
/-! The three-coordinate slice and the three periodic
coefficients in the four-coordinate count. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def tri (a b r : ℚ) := (a+1-b/2)*((b+2)^2-r)/4

theorem slice_eq (h : b ≤ a) :
    (slice a b : ℚ) = tri a b (b%2:ℕ) := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hb : b < 2
    · rw [slice_start hb,line_eq h]
      interval_cases b <;> norm_num [tri] <;> ring
    obtain ⟨b,rfl⟩ : ∃ t,b=t+2 := ⟨b-2,by omega⟩
    obtain ⟨a,rfl⟩ : ∃ t,a=t+1 := ⟨a-1,by omega⟩
    rw [slice_step,Nat.cast_add,line_eq h,ih b (by omega) (by omega),Nat.add_mod_right]
    unfold tri
    push_cast
    ring

def coefA : ℕ → ℚ
  | 0 => 864 | 1 => 660 | 2 => 672 | 3 => 756 | 4 => 768 | _ => 564

def coefB : ℕ → ℚ
  | 0 => 360 | 1 => 446 | 2 => 424 | 3 => 414 | 4 => 392 | _ => 478

def coefC : ℕ → ℚ
  | 0 => 864 | 1 => 655 | 2 => 608 | 3 => 783 | 4 => 736 | _ => 527

def quartic (a b : ℚ) :=
  (a*(24*b^3+252*b^2+792*b) - 11*b^4-94*b^3-132*b^2)/864

def portion (a b : ℚ) (r : ℕ) :=
  quartic a b + (a*coefA r + b*coefB r + coefC r)/864

theorem coefficients (r : ℕ) (h : r < 6) :
    coefA ((r+3)%6) - coefA r = 108-216*(((r+3)%2:ℕ):ℚ) ∧
    coefB ((r+3)%6) - coefB r = -54+108*(((r+3)%2:ℕ):ℚ) ∧
    coefA ((r+3)%6) + 3*coefB ((r+3)%6) + coefC ((r+3)%6) - coefC r =
      2025-108*(((r+3)%2:ℕ):ℚ) := by
  interval_cases r <;> norm_num [coefA,coefB,coefC]

end Pine71.Census
end
end

/- AsterCensusShell71 -/
section
/-! The increase of the three-coordinate count at an adjacent
index. The formula remains valid one step beyond the diagonal. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

theorem line_edge (a : ℕ) :
    (line a (a+1):ℚ) = ((a:ℚ)+2)*(a+1-((a:ℚ)+1)/2) := by
  have h : line a (a+1) = line a a := by
    rw [line,line,sum_range_succ,Nat.sub_self,add_zero]
  rw [h,line_eq (le_refl _)]
  ring

theorem slice_edge (h : b ≤ a+1) :
    (slice a b:ℚ) = tri a b (b%2:ℕ) := by
  rcases (show b ≤ a ∨ b = a+1 by omega) with hh|rfl
  · exact slice_eq hh
  cases a with
  | zero => rw [slice_start (by decide),line_edge];norm_num [tri]
  | succ a =>
    rw [slice_step,Nat.cast_add,line_edge, slice_eq (le_refl _),show (a+1+1)%2=a%2 by omega]
    unfold tri
    push_cast
    ring

theorem slice_shell (h : b ≤ a) :
    ((4*(a:ℚ)*b-3*(b:ℚ)^2)/8) ≤
      (slice a (b+1):ℚ)-slice a b := by
  rw [slice_edge (Nat.add_le_add_right h 1),slice_eq h,Nat.cast_add,Nat.cast_one]
  have ha : (b:ℚ) ≤ a := by exact_mod_cast h
  unfold tri
  rcases (show b%2=0 ∧ (b+1)%2=1 ∨ b%2=1 ∧ (b+1)%2=0 by omega) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rw [h₁,h₂,Nat.cast_zero,Nat.cast_one] <;> nlinarith

theorem slice_cap (h : b ≤ a) : (slice a b:ℚ) ≤ tri a b 0 := by
  rw [slice_eq h]
  unfold tri
  have h₁ : (b:ℚ) ≤ a := by exact_mod_cast h
  have h₂ : 0 ≤ (a:ℚ)+1-(b:ℚ)/2 := by linarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_nonneg _) _) h₂) (by norm_num)

end Pine71.Census
end
end

/- AsterViewRank71 -/
section
/-! The two-cap filtration sampled along the tile ray has exactly the
Hilbert function of the tile embedding. This identifies all leading coefficients. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Fintype σ] {P I : Ideal (MvPolynomial σ E)}
  {a b c d e n m l : ℕ} {F G H : MvPolynomial σ E}
  {u v : MvPolynomial σ E ⧸ P}
  {V : Submodule E (MvPolynomial σ E)}
  {U D : Submodule E (MvPolynomial σ E ⧸ P)}

namespace Box
variable (B : Box σ)

theorem tile_weight {w : σ → ℕ} (hw : ∀ i : B.Exps 1,Finsupp.weight w i.val ≤ a)
    {f : MvPolynomial (B.Exps 1) E} (h : f.totalDegree ≤ n) :
    WeightCap w (a*n) ((B.chart E).tile f) := by
  have h' := (WeightCap.of_total h).scale a
  refine h'.substitute (B.chart E).tile.toRingHom ?_ ?_
  · intro c
    change WeightCap w 0 ((B.chart E).tile (C c))
    rw [show (B.chart E).tile (C c) = C c from (B.chart E).tile.commutes _]
    exact WeightCap.const _
  intro i
  change WeightCap w (a*1) ((B.chart E).tile (MvPolynomial.X i))
  rw [B.tile_var,mul_one]
  intro j hj
  rw [support_monomial,ite_eq_right one_ne_zero,mem_singleton] at hj
  rw [hj]
  exact hw i

theorem view_chart (P : Ideal (MvPolynomial σ E)) (n : ℕ) :
    B.view P (B.a*n) (B.b*n) =
      (quotientDegreeLE ((B.chart E).pull P) n).map ((B.chart E).factor P).toLinearMap := by
  ext u
  rw [B.mem_view]
  constructor
  · rintro ⟨F,hF,rfl⟩
    obtain ⟨h₁,h₂⟩ := B.mem_frame.mp hF
    obtain ⟨G,hG,rfl⟩ := B.lift h₁ h₂
    exact ⟨_,mk_mem_quotientDegreeLE hG,rfl⟩
  rintro ⟨v,hv,rfl⟩
  obtain ⟨F,hF,rfl⟩ := mem_quotientDegreeLE.mp hv
  refine ⟨_,B.mem_frame.mpr ⟨B.tile_weight (fun i => ?_) hF,B.tile_weight (fun i => ?_) hF⟩,rfl⟩
  · simpa using i.property.1
  · simpa using i.property.2

theorem size_chart (P : Ideal (MvPolynomial σ E)) (n : ℕ) :
    B.size P (B.a*n) (B.b*n) = affineHilbertFunction ((B.chart E).pull P) n := by
  rw [size,B.view_chart]
  exact (Submodule.equivMapOfInjective ((B.chart E).factor P).toLinearMap
    ((B.chart E).factor_bij P).1 _).finrank_eq.symm

theorem size_eventual (P : Ideal (MvPolynomial σ E)) :
    ∀ᶠ n : ℕ in atTop, (affineHilbertPolynomial ((B.chart E).pull P)).eval (n:ℚ) =
      (B.size P (B.a*n) (B.b*n):ℚ) := by
  simp_rw [B.size_chart]
  exact eventually_eval_affineHilbertPolynomial _

end Box
end Pine71
end
end

/- AsterPrincipalView71 -/
section
/-! Exact rank loss modulo a hypersurface. Multiplying by its equation
adds both weighted total degrees, including when one weight is zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Fintype σ] {P I : Ideal (MvPolynomial σ E)}
  {a b c d e n m l : ℕ} {F G H : MvPolynomial σ E}
  {u v : MvPolynomial σ E ⧸ P}
  {V : Submodule E (MvPolynomial σ E)}
  {U D : Submodule E (MvPolynomial σ E ⧸ P)}

theorem filtered_rank {E M N : Type} [Field E] [AddCommGroup M] [AddCommGroup N]
    [Module E M] [Module E N] (f : M →ₗ[E] N) (V : Submodule E M)
    [FiniteDimensional E V] :
    finrank E (V.map f) + finrank E (V ⊓ LinearMap.ker f : Submodule E M) =
      finrank E V := by
  let g := f.domRestrict V
  have hr : LinearMap.range g = V.map f := by
    ext y
    exact ⟨fun ⟨x,h⟩ => ⟨x,x.property,h⟩,fun ⟨x,h,h'⟩ => ⟨⟨x,h⟩,h'⟩⟩
  have hk : (LinearMap.ker g).map V.subtype = V ⊓ LinearMap.ker f := by
    ext x
    exact ⟨fun ⟨p,hp,he⟩ => he ▸ ⟨p.property,hp⟩,fun ⟨h,h'⟩ => ⟨⟨x,h⟩,h',rfl⟩⟩
  have hf := g.finrank_range_add_finrank_ker
  rw [hr] at hf
  rw [←hk,(Submodule.equivMapOfInjective V.subtype V.subtype_injective _).finrank_eq.symm]
  exact hf

namespace Box
variable (B : Box σ)

theorem frame_div (h : F*G ∈ B.frame E (a+c) (b+d)) (hF : F ≠ 0)
    (hS : weightedTotalDegree B.S F = a) (hT : weightedTotalDegree B.T F = b) :
    G ∈ B.frame E c d := by
  by_cases hG : G = 0
  · rw [hG];exact Submodule.zero_mem _
  obtain ⟨hs,ht⟩ := B.mem_frame.mp h
  rw [←cap_equiv,weight_mul _ hF hG,hS] at hs
  rw [←cap_equiv,weight_mul _ hF hG,hT] at ht
  exact B.mem_frame.mpr ⟨cap_equiv.mp (by omega),cap_equiv.mp (by omega)⟩

theorem frame_ker (hF : F ≠ 0) (hS : weightedTotalDegree B.S F = a)
    (hT : weightedTotalDegree B.T F = b) (c d : ℕ) :
    B.frame E (a+c) (b+d) ⊓ LinearMap.ker
      (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap =
      (B.frame E c d).map (LinearMap.mul E _ F) := by
  have h : F ∈ B.frame E a b :=
    B.mem_frame.mpr ⟨cap_equiv.mp hS.le,cap_equiv.mp hT.le⟩
  ext G
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change G ∈ _ ∧ Ideal.Quotient.mk _ G = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨hg,L,rfl⟩
    exact ⟨L,B.frame_div hg hF hS hT,rfl⟩
  rintro ⟨L,hL,rfl⟩
  exact ⟨B.frame_mul h hL,L,rfl⟩

theorem size_principal (hF : F ≠ 0) (hS : weightedTotalDegree B.S F = a)
    (hT : weightedTotalDegree B.T F = b) (c d : ℕ) :
    B.size (Ideal.span {F}) (a+c) (b+d) + B.count c d = B.count (a+c) (b+d) := by
  have h := filtered_rank (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap
    (B.frame E (a+c) (b+d))
  rw [B.frame_ker hF hS hT,
    (Submodule.equivMapOfInjective (LinearMap.mul E _ F)
      (fun _ _ he => mul_left_cancel₀ hF he) _).finrank_eq.symm,
    B.frame_rank,B.frame_rank] at h
  exact h

theorem size_zero (hF : F ≠ 0)
    (h : a < weightedTotalDegree B.S F ∨ b < weightedTotalDegree B.T F) :
    B.size (Ideal.span {F}) a b = B.count a b := by
  let L := (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap
  have hm : B.frame E a b ⊓ LinearMap.ker L = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro G hG
    obtain ⟨hg,he⟩ := Submodule.mem_inf.mp hG
    have hh : Ideal.Quotient.mk (Ideal.span {F}) G = 0 := LinearMap.mem_ker.mp he
    obtain ⟨Q,rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh)
    by_cases hQ : Q = 0
    · rw [hQ,mul_zero];exact Submodule.zero_mem _
    obtain ⟨hs,ht⟩ := B.mem_frame.mp hg
    rw [←cap_equiv,weight_mul _ hF hQ] at hs ht
    omega
  have h' := filtered_rank L (B.frame E a b)
  rw [hm,finrank_bot,add_zero,B.frame_rank] at h'
  exact h'

end Box
end Pine71
end
end

/- AsterGraphShell71 -/
section
/-! A lower estimate for the extra index column, and the
associated upper estimate for a graph quotient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.HalyardP16
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def shell (s v : ℚ) := (4*s*v-3*v^2)/24

theorem shell_pos (hs : v ≤ s) : 0 ≤ shell s v := by
  have he : (v:ℚ) ≤ s := by exact_mod_cast hs
  unfold shell
  nlinarith

theorem raw_shell (hv : 1 < v) (hs : v ≤ s) (n : ℕ) :
    shell s v * (n:ℚ)^3 ≤ (raw s v (s*n) (v*n+1):ℚ) - raw s v (s*n) (v*n) := by
  induction n with
  | zero =>
    rw [mul_zero,mul_zero,zero_add,raw_start hv,raw_start (by omega),
      slice_edge (le_refl _),slice_eq (le_refl _)]
    norm_num [tri]
  | succ n ih =>
    have hh := slice_shell (Nat.mul_le_mul_right (n+1) hs)
    have h₁ := mul_le_mul_of_nonneg_left
      (show ((n:ℚ)+1)^3 - (n:ℚ)^3 ≤ 3*((n:ℚ)+1)^2 by
        linarith only [(show (0:ℚ) ≤ n by positivity)]) (shell_pos hs)
    rw [Nat.mul_succ,Nat.mul_succ,add_right_comm _ v 1,raw_step (by omega),raw_step (by omega),
      add_right_comm _ 1 v]
    simp only [Nat.cast_succ,Nat.cast_add,Nat.cast_one]
    rw [Nat.mul_succ,Nat.mul_succ,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at hh
    unfold shell at *
    linarith only [ih,hh,h₁]

variable {E : Type} [Field E] {F H : MvPolynomial Coord E}

theorem factor_bound (hF : F ≠ 0) (hf : H ∣ F) (h : F ∈ B.frame E a b) (c d : ℕ) :
    B.size (Ideal.span {H}) (a+c) (b+d) + B.count c d ≤ B.count (a+c) (b+d) := by
  have hk : (B.frame E c d).map (LinearMap.mul E _ F) ≤
      B.frame E (a+c) (b+d) ⊓ LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap := by
    rintro _ ⟨G,hG,rfl⟩
    exact ⟨B.frame_mul h hG,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      (dvd_mul_of_dvd_left hf _))⟩
  have hl := Submodule.finrank_mono hk
  rw [(Submodule.equivMapOfInjective (LinearMap.mul E _ F)
    (fun _ _ he => mul_left_cancel₀ hF he) _).finrank_eq.symm,B.frame_rank] at hl
  rw [←B.frame_rank E (a+c),←filtered_rank (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap]
  exact Nat.add_le_add_left hl _

end Pine71.Census
end
end

/- AsterAvoid71 -/
section
/-! Avoiding a finite family of primes suffices for multiplication by a
general section to have kernel annihilated by a power of the base ideal. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R] {I J A P : Ideal R} {g x : R} {m n : ℕ}
  {E : Type} [Field E] [Algebra E R] {V : Submodule E R}

def Filtered (A I : Ideal R) (g : R) : Prop :=
  ∃ N : ℕ,∀ x : R,g*x ∈ I → ∀ y ∈ A^N,y*x ∈ I

theorem Filtered.join {f : R} (h : Filtered A (I ⊔ Ideal.span {f}) g)
    (h' : Filtered A (I.colon {f}) g) : Filtered A I g := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨a+b,fun x hx y hy => ?_⟩
  rw [pow_add] at hy
  have hh : ∀ z ∈ A^a,∀ w ∈ A^b,z*w*x ∈ I := by
    intro z hz w hw
    obtain ⟨i,hi,r,hr,hzr⟩ := Submodule.mem_sup.mp
      (ha x (Ideal.mem_sup_left hx) z hz)
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hr
    have hg : g*u ∈ I.colon {f} := by
      apply Submodule.mem_colon_singleton.mpr
      rw [smul_eq_mul,mul_assoc,mul_comm u f]
      have hh := I.sub_mem (Ideal.mul_mem_left _ z hx) (Ideal.mul_mem_left _ g hi)
      rw [mul_left_comm z g,←mul_sub,←hzr,add_sub_cancel_left] at hh
      simpa only [mul_comm u f] using hh
    have hc := Submodule.mem_colon_singleton.mp (hb u hg w hw)
    rw [smul_eq_mul,mul_assoc,mul_comm u f] at hc
    rw [mul_comm z w,mul_assoc,←hzr,mul_add]
    exact I.add_mem (Ideal.mul_mem_left _ _ hi) hc
  refine Submodule.mul_induction_on (C:=fun t => t*x ∈ I) hy hh ?_
  intro p q hp hq
  rw [add_mul]
  exact I.add_mem hp hq

theorem divide_nonprime (hp : ¬ I.IsPrime) (ht : I ≠ ⊤) :
    ∃ f, I < I ⊔ Ideal.span {f} ∧ I < I.colon {f} := by
  have hn : ∃ f g,f*g ∈ I ∧ f ∉ I ∧ g ∉ I := by
    by_contra! h
    exact hp ⟨ht,fun {f g} hm => or_iff_not_imp_left.mpr (h f g hm)⟩
  obtain ⟨f,g,hfg,hf,hg⟩ := hn
  refine ⟨g,lt_of_le_not_ge le_sup_left ?_,lt_of_le_not_ge Ideal.le_colon ?_⟩
  · exact fun h => hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  exact fun h => hf (h (Submodule.mem_colon_singleton.mpr hfg))

theorem filter_tests [IsNoetherianRing R] (A I : Ideal R) :
    ∃ U : Finset (Ideal R), (∀ P ∈ U, P.IsPrime ∧ ¬ A ≤ P) ∧
      ∀ g : R,(∀ P ∈ U,g ∉ P) → Filtered A I g := by
  induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
  | h I ih =>
    by_cases hi : A ≤ I
    · refine ⟨∅,by simp,fun _ _ => ⟨1,fun x _ y hy => Ideal.mul_mem_right _ _
        (hi (by rwa [pow_one] at hy))⟩⟩
    by_cases hp : I.IsPrime
    · refine ⟨{I},by simpa using And.intro hp hi,fun g hg => ⟨0,fun x hx y _ => ?_⟩⟩
      exact Ideal.mul_mem_left _ _ ((hp.mem_or_mem hx).resolve_left (hg _ (mem_singleton_self _)))
    have ht : I ≠ ⊤ := fun he => hi (by rw [he];exact le_top)
    obtain ⟨f,h₁,h₂⟩ := divide_nonprime hp ht
    obtain ⟨U,hu,ha⟩ := ih _ h₁
    obtain ⟨V,hv,hb⟩ := ih _ h₂
    refine ⟨U∪V,fun P h => (mem_union.mp h).elim (hu P) (hv P),fun g hg => ?_⟩
    exact (ha g (fun P h => hg P (mem_union_left _ h))).join
      (hb g (fun P h => hg P (mem_union_right _ h)))

theorem exists_section [Infinite E] {F : Type} [AddCommGroup F] [Module E F]
    (L : F →ₗ[E] R) (U : Finset (Ideal R))
    (h : ∀ P ∈ U, ¬ Ideal.span (Set.range L) ≤ P) :
    ∃ x : F, ∀ P ∈ U,L x ∉ P := by
  let V (P : U) := Submodule.comap L (P.val.restrictScalars E)
  have hv (P : U) : V P ≠ ⊤ := by
    intro hh
    apply h P.val P.property
    apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change x ∈ V P
    rw [hh];trivial
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V hv
  exact ⟨x,fun P hp => hx ⟨P,hp⟩⟩

theorem choose_filter [Infinite E] [IsNoetherianRing R] {F : Type}
    [AddCommGroup F] [Module E F] (L : F →ₗ[E] R) (I : Ideal R) :
    ∃ x : F,Filtered (Ideal.span (Set.range L)) I (L x) := by
  obtain ⟨U,hu,hf⟩ := filter_tests (Ideal.span (Set.range L)) I
  obtain ⟨x,hx⟩ := exists_section L U (fun P hp => (hu P hp).2)
  exact ⟨x,hf _ hx⟩

end Pine71
end
end

/- AsterArtin71 -/
section
/-! From annihilation of the kernel by a power to actual injectivity
after restricting the source to sufficiently high powers. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R] {I J A P : Ideal R} {g x : R} {m n : ℕ}
  {E : Type} [Field E] [Algebra E R] {V : Submodule E R}

theorem artin [IsNoetherianRing R] (I A : Ideal R) (n : ℕ) :
    ∃ k : ℕ,I^k ⊓ A ≤ I^n*A := by
  obtain ⟨k,hk⟩ := I.exists_pow_inf_eq_pow_smul A
  refine ⟨n+k,?_⟩
  have h := hk (n+k) (by omega)
  change I^(n+k)*⊤ ⊓ A = I^(n+k-k)*(I^k*⊤ ⊓ A) at h
  rw [Ideal.mul_top,Ideal.mul_top,Nat.add_sub_cancel] at h
  rw [h]
  exact Ideal.mul_mono le_rfl inf_le_right

theorem Filtered.injective [IsNoetherianRing R] (h : Filtered A I g) :
    ∃ k : ℕ,∀ x ∈ A^k,g*x ∈ I → x ∈ I := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,hk⟩ := artin A (I.colon {g}) n
  have hh : A^n * (I.colon {g}) ≤ I := by
    rw [Ideal.mul_le]
    intro a ha b hb
    have hv := Submodule.mem_colon_singleton.mp hb
    rw [smul_eq_mul,mul_comm] at hv
    exact hn b hv a ha
  refine ⟨k,fun x hx h' => hh (hk ⟨hx,Submodule.mem_colon_singleton.mpr ?_⟩)⟩
  rwa [smul_eq_mul,mul_comm]

theorem Filtered.tower [IsNoetherianRing R] (h : Filtered A I g) :
    ∃ k : ℕ,∀ n : ℕ,∀ x ∈ A^k,g^n*x ∈ I → x ∈ I := by
  obtain ⟨k,hk⟩ := h.injective
  refine ⟨k,fun n x hx h' => ?_⟩
  induction n with
  | zero => simpa using h'
  | succ n ih =>
    apply ih
    rw [pow_succ',mul_assoc] at h'
    exact hk _ (Ideal.mul_mem_left _ _ hx) h'

theorem filtered_powers [IsNoetherianRing R] [IsDomain R] (I : Ideal R)
    (hg : g ≠ 0) (h : ∃ k : ℕ,∀ n ≥ k,∀ x ∈ I^n,g*x ∈ I^(n+2) → x ∈ I^(n+1)) :
    ∃ N : ℕ,∀ n ≥ N,∀ x : R,g*x ∈ I^(n+1) → x ∈ I^n := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨m,hm⟩ := artin I (Ideal.span {g}) k
  refine ⟨k+m,fun n hn x hx => ?_⟩
  have hb : g*x ∈ I^k * Ideal.span {g} :=
    hm ⟨Ideal.pow_le_pow_right (by omega) hx,Ideal.mem_span_singleton.mpr (dvd_mul_right ..)⟩
  have he : x ∈ I^k := by
    rw [Ideal.mul_comm,Ideal.mem_span_singleton_mul] at hb
    obtain ⟨a,ha,ha'⟩ := hb
    rwa [←mul_left_cancel₀ hg ha']
  suffices ∀ d ≥ k,d ≤ n → x ∈ I^d from this n (by omega) le_rfl
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => exact fun _ => he
  | succ d hd ih =>
    intro h'
    exact hk d hd x (ih (by omega)) (Ideal.pow_le_pow_right (by omega) hx)

end Pine71
end
end

/- AsterSuper71 -/
section
/-! A general element of a linear system gives an eventual injective
map R/I^n → R/I^(n+1). The Rees algebra is the only graded ring
needed for the argument. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R] {I J A P : Ideal R} {g x : R} {m n : ℕ}
  {E : Type} [Field E] [Algebra E R] {V : Submodule E R}

namespace Rees
open Polynomial

def initial (I : Ideal R) : Ideal (reesAlgebra I) where
  carrier := {p | ∀ n,p.val.coeff n ∈ I^(n+1)}
  zero_mem' := by intro n;simp
  add_mem' := by
    intro p q hp hq n
    change (p.val+q.val).coeff n ∈ _
    rw [coeff_add]
    exact Ideal.add_mem _ (hp n) (hq n)
  smul_mem' := by
    intro p q hq n
    change (p.val*q.val).coeff n ∈ _
    rw [coeff_mul]
    apply Ideal.sum_mem
    rintro ⟨a,b⟩ hab
    have hh : a+b=n := mem_antidiagonal.mp hab
    rw [←hh,add_assoc,pow_add]
    exact Ideal.mul_mem_mul (p.property a) (hq b)

def mono (hx : x ∈ I^n) : reesAlgebra I :=
  ⟨monomial n x,reesAlgebra.monomial_mem.mpr hx⟩

theorem initial_mono (hx : x ∈ I^n) : mono hx ∈ initial I ↔ x ∈ I^(n+1) := by
  change (∀ i,(monomial n x).coeff i ∈ I^(i+1)) ↔ _
  constructor
  · intro h;simpa using h n
  intro h i
  rw [coeff_monomial,Finsupp.single_apply]
  split
  · subst i;exact h
  exact Ideal.zero_mem _

def vector (I : Ideal R) : I →ₗ[R] reesAlgebra I where
  toFun x := mono (show x.val ∈ I^1 by rw [pow_one];exact x.property)
  map_add' x y := Subtype.ext (by change monomial 1 (x.val+y.val) = _;exact map_add _ _ _)
  map_smul' c x := Subtype.ext (by
    change monomial 1 (c • x.val) = c • (monomial 1 x.val)
    exact map_smul _ _ _)

def positive (I : Ideal R) := Ideal.span (Set.range (vector I))

theorem positive_pow (hx : x ∈ I^n) : mono hx ∈ (positive I)^n := by
  induction n generalizing x with
  | zero => rw [pow_zero,Ideal.one_eq_top];trivial
  | succ n ih =>
    have hh : x ∈ I^n*I := by rwa [←pow_succ]
    have aux : ∀ y ∈ I^n*I,∀ hy : y ∈ I^(n+1),mono hy ∈ positive I^(n+1) := by
      intro y hy
      refine Submodule.mul_induction_on' (C:=fun z _ =>
        ∀ hz : z ∈ I^(n+1),mono hz ∈ positive I^(n+1)) ?_ ?_ hy
      · intro a ha b hb hab
        have he : mono hab = mono ha * vector I ⟨b,hb⟩ := by
          apply Subtype.ext
          exact (monomial_mul_monomial _ _ _ _).symm
        rw [he,pow_succ]
        exact Ideal.mul_mem_mul (ih ha) (Ideal.subset_span (Set.mem_range_self _))
      · intro a ha b hb h₁ h₂ hab
        have ha' : a ∈ I^(n+1) := by rwa [pow_succ]
        have hb' : b ∈ I^(n+1) := by rwa [pow_succ]
        have he : mono hab = mono ha' + mono hb' := Subtype.ext (map_add (monomial (n+1)) _ _)
        rw [he]
        exact Ideal.add_mem _ (h₁ ha') (h₂ hb')
    exact aux x hh hx

theorem eventual [IsNoetherianRing R] {f : I}
    (h : Filtered (positive I) (initial I) (vector I f)) :
    ∃ k : ℕ,∀ n ≥ k,∀ x ∈ I^n,f.val*x ∈ I^(n+2) → x ∈ I^(n+1) := by
  obtain ⟨k,hk⟩ := h.injective
  refine ⟨k,fun n hn x hx he => ?_⟩
  apply (initial_mono hx).mp
  apply hk _ (Ideal.pow_le_pow_right hn (positive_pow hx))
  have hm : f.val*x ∈ I^(n+1) := Ideal.pow_le_pow_right (by omega) he
  have he' : vector I f*mono hx = mono hm := by
    apply Subtype.ext
    change monomial 1 f.val * monomial n x = monomial (n+1) (f.val*x)
    rw [monomial_mul_monomial,add_comm 1]
  rw [he']
  exact (initial_mono hm).mpr he

end Rees
end Pine71
end
end

/- AsterSuperChoice71 -/
section
/-! Choosing a nonzero element of the prescribed linear system. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R] {I J A P : Ideal R} {g x : R} {m n : ℕ}
  {E : Type} [Field E] [Algebra E R] {V : Submodule E R}

theorem filter_nonzero [Infinite E] [IsNoetherianRing R] {F : Type}
    [AddCommGroup F] [Module E F] (L : F →ₗ[E] R) (I : Ideal R)
    (hL : ∃ x,L x ≠ 0) :
    ∃ x : F,L x ≠ 0 ∧ Filtered (Ideal.span (Set.range L)) I (L x) := by
  obtain ⟨U,hu,hf⟩ := filter_tests (Ideal.span (Set.range L)) I
  have ht (P : Ideal R) (hp : P ∈ insert ⊥ U) : ¬ Ideal.span (Set.range L) ≤ P := by
    rcases mem_insert.mp hp with rfl | hp
    · obtain ⟨x,hx⟩ := hL
      exact fun he => hx (he (Ideal.subset_span (Set.mem_range_self x)))
    exact (hu P hp).2
  obtain ⟨x,hx⟩ := exists_section L _ ht
  exact ⟨x,hx _ (mem_insert_self ..),hf _ (fun P hp => hx P (mem_insert_of_mem hp))⟩

namespace Rees

variable {F : Type} [AddCommGroup F] [Module E F] (L : F →ₗ[E] R)

def imageIdeal := Ideal.span (Set.range L)
def toIdeal : F →ₗ[E] imageIdeal L :=
  L.codRestrict ((imageIdeal L).restrictScalars E)
    (fun x => Ideal.subset_span (Set.mem_range_self x))

theorem image_vector :
    positive (imageIdeal L) =
      Ideal.span (Set.range (fun x => vector (imageIdeal L) (toIdeal L x))) := by
  let I := imageIdeal L
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    let A := Ideal.span (Set.range (fun x => vector I (toIdeal L x)))
    suffices ∀ y ∈ Ideal.span (Set.range L),∀ hy : y ∈ I,vector I ⟨y,hy⟩ ∈ A from
      this x hx hx
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z,rfl⟩ := hy
      intro _
      exact Ideal.subset_span (Set.mem_range_self z)
    | zero => intro _;exact (map_zero (vector I)).symm ▸ A.zero_mem
    | add a b ha hb h₁ h₂ =>
      intro _
      change vector I (⟨a,ha⟩ + ⟨b,hb⟩) ∈ A
      rw [map_add]
      exact A.add_mem (h₁ ha) (h₂ hb)
    | smul c a ha h₁ =>
      intro _
      change vector I (c • (⟨a,ha⟩:I)) ∈ A
      rw [map_smul,Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (h₁ ha)
  apply Ideal.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact Ideal.subset_span (Set.mem_range_self _)

theorem choose [Infinite E] [IsNoetherianRing R] [IsDomain R]
    (hL : ∃ x,L x ≠ 0) :
    ∃ x : F,L x ≠ 0 ∧ ∃ N : ℕ,∀ n ≥ N,∀ y : R,L x*y ∈ imageIdeal L^(n+1) →
      y ∈ imageIdeal L^n := by
  let I := imageIdeal L
  letI : Algebra E (reesAlgebra I) := ((algebraMap R (reesAlgebra I)).comp
      (algebraMap E R)).toAlgebra
  letI : IsScalarTower E R (reesAlgebra I) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let L' := ((vector I).restrictScalars E).comp (toIdeal L)
  have hl : ∃ x,L' x ≠ 0 := by
    obtain ⟨x,hx⟩ := hL
    refine ⟨x,fun h => hx ?_⟩
    have hh := congrArg (fun p : reesAlgebra I => p.val.coeff 1) h
    change (Polynomial.monomial 1 (L x)).coeff 1 = (0 : Polynomial R).coeff 1 at hh
    simpa using hh
  obtain ⟨x,hx,h⟩ := filter_nonzero L' (initial I) hl
  have hx' : L x ≠ 0 := by
    intro h'
    apply hx
    change vector I (toIdeal L x) = 0
    rw [show toIdeal L x = 0 from Subtype.ext h',map_zero]
  refine ⟨x,hx',filtered_powers I hx' ?_⟩
  apply eventual (f:=toIdeal L x)
  rw [image_vector]
  exact h

end Rees
end Pine71
end
end

/- AsterSuperLift71 -/
section
/-! Eventual colon equality for a linear system modulo a prime. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R] {I J A P : Ideal R} {g x : R} {m n : ℕ}
  {E : Type} [Field E] [Algebra E R] {V : Submodule E R}

variable [IsNoetherianRing R]

theorem choose_colon [Infinite E] (hP : P.IsPrime)
    (hV : ∃ x ∈ V,x ∉ P) :
    ∃ f ∈ V,f ∉ P ∧ ∃ N : ℕ,∀ n ≥ N,
      (P ⊔ Ideal.span (V : Set R)^(n+1)).colon {f} =
      P ⊔ Ideal.span (V : Set R)^n := by
  let _ := hP
  let π := Ideal.Quotient.mk P
  let L : V →ₗ[E] R ⧸ P := (Ideal.Quotient.mkₐ E P).toLinearMap.comp V.subtype
  have hz : ∃ x,L x ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := hV
    exact ⟨⟨x,hx⟩,fun h => hx' (Ideal.Quotient.eq_zero_iff_mem.mp h)⟩
  obtain ⟨f,hf,N,hN⟩ := Rees.choose L hz
  have hc : Rees.imageIdeal L = (Ideal.span (V : Set R)).map π := by
    rw [Rees.imageIdeal,Ideal.map_span]
    congr 1
    ext y
    exact ⟨fun ⟨x,hx⟩ => ⟨x,x.property,hx⟩,fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩⟩
  have he (n : ℕ) :
      (Rees.imageIdeal L^n).comap π = P ⊔ Ideal.span (V : Set R)^n := by
    rw [hc,←Ideal.map_pow,Ideal.comap_map_of_surjective' π Ideal.Quotient.mk_surjective,
      Ideal.mk_ker,sup_comm]
  refine ⟨f,f.property,fun h => hf (Ideal.Quotient.eq_zero_iff_mem.mpr h),N,fun n hn => ?_⟩
  ext y
  rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm,←he,←he,
    Ideal.mem_comap,map_mul,Ideal.mem_comap]
  constructor
  · exact hN n hn _
  intro h
  rw [pow_succ']
  exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self f)) h

theorem choose_second [Infinite E] (V : Submodule E R) (I : Ideal R) :
    ∃ g ∈ V,Filtered (Ideal.span (V : Set R)) I g := by
  obtain ⟨g,hg⟩ := choose_filter V.subtype I
  have he : Set.range V.subtype = (V : Set R) := by ext;simp
  rw [he] at hg
  exact ⟨g,g.property,hg⟩

end Pine71
end
end

/- AsterFixed71 -/
section
/-! Finite avoidance for top dimensional components, with an application
to sections supported in a smaller fixed scheme. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

variable {A C K W : Ideal (MvPolynomial σ E)} {f : MvPolynomial σ E} {m n r : ℕ}
  {V : Submodule E (MvPolynomial σ E)}

theorem top_primes (hI : dim I ≤ d) (hd : 0 < d) :
    ∃ S : Finset (Ideal (MvPolynomial σ E)),
      ∀ P, P ∈ S ↔ I ≤ P ∧ P.IsPrime ∧ dim P = d := by
  induction I using WellFounded.induction (wellFounded_gt (α:=Ideal (MvPolynomial σ E))) with
  | h I ih =>
    by_cases ht : I = ⊤
    · subst I
      exact ⟨∅,fun P => ⟨fun h => (notMem_empty _ h).elim,fun ⟨h,hp,_⟩ =>
        (hp.ne_top (top_le_iff.mp h)).elim⟩⟩
    by_cases hp : I.IsPrime
    · refine ⟨({I}:Finset _).filter (fun P => dim P = d),fun P => ?_⟩
      rw [mem_filter,mem_singleton]
      refine ⟨fun ⟨e,h⟩ => ⟨e.ge,e.symm ▸ hp,h⟩,fun ⟨hi,_,h⟩ => ⟨?_,h⟩⟩
      apply le_antisymm _ hi
      intro x hx
      by_contra hn
      have h₁ := cut_drop hp hn
      have h₂ := natDegree_affineHilbertPolynomial_le_of_le
        (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hx))
      change dim P ≤ dim (I ⊔ Ideal.span {x}) at h₂
      omega
    obtain ⟨x,h₁,h₂⟩ := divide_nonprime hp ht
    obtain ⟨U,hu⟩ := ih _ h₁ ((natDegree_affineHilbertPolynomial_le_of_le h₁.le).trans hI)
    obtain ⟨V,hv⟩ := ih _ h₂ ((natDegree_affineHilbertPolynomial_le_of_le h₂.le).trans hI)
    refine ⟨U∪V,fun P => ?_⟩
    rw [mem_union,hu,hv]
    refine ⟨fun h => h.elim (fun h => ⟨h₁.le.trans h.1,h.2⟩) (fun h => ⟨h₂.le.trans h.1,h.2⟩),
      fun ⟨hi,hp,he⟩ => ?_⟩
    by_cases hx : x ∈ P
    · exact Or.inl ⟨sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hx),hp,he⟩
    exact Or.inr ⟨fun y hy =>
      (hp.mem_or_mem (hi (Submodule.mem_colon_singleton.mp hy))).resolve_right hx,hp,he⟩

theorem RateCap.fixed [Infinite E] (h : RateCap B W T u w d b) (hb : 0 ≤ b)
    (hd : 0 < d) (hI : dim I ≤ d) (hi : I ≤ W) (hm : K*W ≤ I)
    (hk : ∀ P : Ideal (MvPolynomial σ E), I ≤ P → P.IsPrime → dim P = d → ¬ K ≤ P) :
    Cap (load I T u w) d (b*coeff B W d) := by
  obtain ⟨S,hs⟩ := top_primes hI hd
  let L := (K.restrictScalars E).subtype
  have he : Ideal.span (Set.range L) = K := by
    have hr : Set.range L = (K:Set (MvPolynomial σ E)) := by
      ext x
      exact ⟨fun ⟨y,h⟩ => h ▸ y.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
    rw [hr,Ideal.span_eq]
  obtain ⟨x,hx⟩ := exists_section L S (by
    rw [he]
    intro P hp
    obtain ⟨hi,hp,hd⟩ := (hs _).mp hp
    exact hk _ hi hp hd)
  have h₁ : RateCap B (I ⊔ Ideal.span {L x}) T u w d 0 := by
    intro P hp hv he
    exact (hx P ((hs P).mpr ⟨le_sup_left.trans hp,hv,he⟩)
      (hp (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))).elim
  have h₂ : W ≤ I.colon {L x} := by
    intro y hy
    apply Submodule.mem_colon_singleton.mpr
    rw [smul_eq_mul,mul_comm]
    exact hm (Ideal.mul_mem_mul x.property hy)
  have hW := (natDegree_affineHilbertPolynomial_le_of_le hi).trans hI
  refine Cap.plus (load_subadd (L x))
    (h₁.all le_rfl hd ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans hI))
    (h.bound hb hd h₂ ((natDegree_affineHilbertPolynomial_le_of_le h₂).trans hW) le_rfl) ?_
  rw [zero_mul,zero_add]
  exact mul_le_mul_of_nonneg_left (coeff_mono h₂ hW) hb

end Pine71
end
end

/- AsterStable71 -/
section
/-! An eventual colon has no remaining zero divisor at the chosen section. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R] {I J A P : Ideal R} {g x : R} {m n : ℕ}
  {E : Type} [Field E] [Algebra E R] {V : Submodule E R}

variable [IsNoetherianRing R]

theorem Filtered.stable (h : Filtered A I g) (h₀ : g ∈ A) (r : ℕ) :
    ∃ m ≥ r, ((I.colon {g^m}).colon {g}) = I.colon {g^m} ∧
      (I.colon {g^m})*(I ⊔ A^m) ≤ I ∧ (I ⊔ Ideal.span {g^m}) ≤ I ⊔ A^m := by
  let series : ℕ →o Ideal R := {
    toFun := fun n => I.colon {g^n}
    monotone' := by
      intro m n h x hx
      have hm := Submodule.mem_colon_singleton.mp hx
      apply Submodule.mem_colon_singleton.mpr
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [smul_eq_mul,pow_add,←mul_assoc]
      exact Ideal.mul_mem_right _ _ hm }
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance series
  obtain ⟨k,hk⟩ := h.tower
  let m := r+n+k
  refine ⟨m,by unfold m;omega,?_,?_,
    sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow h₀ _)) _⟩
  · refine le_antisymm ?_ Ideal.le_colon
    have he := (hn m (by unfold m;omega)).symm.trans (hn (m+1) (by unfold m;omega))
    change I.colon {g^m} = I.colon {g^(m+1)} at he
    refine le_trans ?_ he.ge
    intro x hx
    apply Submodule.mem_colon_singleton.mpr
    rw [smul_eq_mul,pow_succ',←mul_assoc]
    exact Submodule.mem_colon_singleton.mp (Submodule.mem_colon_singleton.mp hx)
  rw [Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  rw [mul_add]
  refine I.add_mem (Ideal.mul_mem_left _ _ ha) (hk m _
    (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by unfold m;omega) hb)) ?_)
  rw [←mul_assoc,mul_comm (g^m)]
  exact Ideal.mul_mem_right _ _ (Submodule.mem_colon_singleton.mp hx)

end Pine71
end
end

/- AsterMoving71 -/
section
/-! A simultaneous pair of sections. The first computes the slope
of the powers of the base ideal and the second separates the moving part. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

variable {A C K W : Ideal (MvPolynomial σ E)} {f : MvPolynomial σ E} {m n r : ℕ}
  {V : Submodule E (MvPolynomial σ E)}

def generated (V : Submodule E (MvPolynomial σ E)) := Ideal.span (V : Set (MvPolynomial σ E))

structure Moving (P : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (d : ℕ) where
  f : MvPolynomial σ E
  g : MvPolynomial σ E
  m : ℕ
  f_mem : f ∈ V
  g_mem : g ∈ V
  proper : f ∉ P
  dim_le : dim (P ⊔ Ideal.span {f}) ≤ d
  colon : ∀ n ≥ m,(P ⊔ generated V^(n+1)).colon {f} = P ⊔ generated V^n
  stable : (((P ⊔ Ideal.span {f}).colon {g^m}).colon {g}) =
    (P ⊔ Ideal.span {f}).colon {g^m}
  annihilates : ((P ⊔ Ideal.span {f}).colon {g^m}) *
    ((P ⊔ Ideal.span {f}) ⊔ generated V^m) ≤ P ⊔ Ideal.span {f}
  order : ((P ⊔ Ideal.span {f}) ⊔ Ideal.span {g^m}) ≤ ((P ⊔ Ideal.span {f}) ⊔ generated V^m)

namespace Moving
theorem exists_pair [Infinite E] (hp : P.IsPrime) (hd : dim P = d+1)
    (hV : ∃ x ∈ V,x ∉ P) : Nonempty (Moving P V d) := by
  obtain ⟨f,hf,hf',N,hN⟩ := choose_colon hp hV
  obtain ⟨g,hg,hh⟩ := choose_second V (P ⊔ Ideal.span {f})
  obtain ⟨m,hm,ha,hb,hc⟩ := hh.stable (Ideal.subset_span hg) N
  exact ⟨⟨f,g,m,hf,hg,hf',(cut_drop hp hf').trans_eq (by rw [hd,Nat.add_sub_cancel]),
    fun _ hn => hN _ (hm.trans hn),ha,hb,hc⟩⟩

variable (p : Moving P V d)

def first := P ⊔ Ideal.span {p.f}
def moving := p.first.colon {p.g^p.m}
def fixed := p.first ⊔ generated V^p.m
def support := p.first ⊔ Ideal.span {p.g^p.m}

theorem dim_first : dim p.first ≤ d := p.dim_le

theorem dim_moving : dim p.moving ≤ d :=
  (natDegree_affineHilbertPolynomial_le_of_le (show p.first ≤ p.moving from Ideal.le_colon)).trans
    p.dim_first

theorem dim_support : dim p.support ≤ d :=
  (natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans p.dim_first

theorem dim_fixed : dim p.fixed ≤ d :=
  (natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans p.dim_first

theorem total : coeff B p.fixed d + coeff B p.moving d ≤ coeff B p.first d :=
  (add_le_add_left (coeff_mono p.order p.dim_support) _).trans
    (coeff_step p.dim_first (p.g^p.m))

theorem avoids (B : Embedding E σ τ)
    (hi : p.moving ≤ I) (hp : I.IsPrime) (hd : dim I = d) : p.g ∉ I := by
  intro hg
  have hh := coeff_step (B:=B) p.dim_moving p.g
  have he : p.moving.colon {p.g} = p.moving := p.stable
  rw [he] at hh
  have h₁ := coeff_mono (B:=B) (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hg))
    ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans p.dim_moving)
  have h₂ := coeff_pos (B:=B) hp.ne_top hd
  linarith only [hh,h₁,h₂]

theorem growth (B : Embedding E σ τ) (hp : P.IsPrime) (hd : dim P = d+1) (j : ℕ) :
    j * coeff B p.fixed d ≤ coeff B (P ⊔ generated V^(p.m+1+j)) d := by
  have hdim (i : ℕ) : dim (P ⊔ generated V^(i+1)) ≤ d := by
    have hle : P ⊔ Ideal.span {p.f^(i+1)} ≤ P ⊔ generated V^(i+1) := sup_le_sup_left
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow (Ideal.subset_span p.f_mem) _)) _
    have hne : p.f^(i+1) ∉ P := fun h => p.proper (hp.mem_of_pow_mem _ h)
    exact (natDegree_affineHilbertPolynomial_le_of_le hle).trans
      ((cut_drop hp hne).trans_eq (by rw [hd,Nat.add_sub_cancel]))
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,Nat.add_zero]
    exact coeff_nonneg (hdim p.m)
  | succ j ih =>
    let k := p.m+1+j
    have h := coeff_step (B:=B) (hdim k) p.f
    rw [p.colon k (by unfold k;omega)] at h
    have hle : P ⊔ generated V^(k+1) ⊔ Ideal.span {p.f} ≤ p.fixed :=
      sup_le (sup_le (le_sup_left.trans le_sup_left)
        ((Ideal.pow_le_pow_right (by unfold k;omega)).trans le_sup_right))
        (le_sup_right.trans le_sup_left)
    have h₁ := coeff_mono (B:=B) hle
      ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans (hdim k))
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (add_le_add h₁ ih).trans h

end Moving
end Pine71
end
end

end
end UnitArc015

section UnitQuinticLocal
/-!
A filtration for the implicit derivative graph. It lives in the original
polynomial ring, so every equality here also holds on non-invariant curves.

Write L for the shift through order three, D for the separant, A for L R
and S for the last partial of D. Read a piece with first index e after
division by D^e. The generators A/D and S*A/D have vertical costs 2 and 1.
The latter consumes a full unit of both base degrees. These two constraints
force a triangular upper half in the sequence of coefficient spaces.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Pine71.Pole
open Finset MvPolynomial Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable {E : Type} [Field E] {d : Derivation ℤ E E}

/-- The fourth derivative is computed as minus the numerator over the denominator. -/
structure Driver (E : Type) [Field E] where
  den : Poly E
  top : Derivation ℤ E E → Poly E

variable {R : Driver E} {F G : Poly E} {a w i j e o t h h' g g' k k' : ℕ}

abbrev shift3 (d : Derivation ℤ E E) := dr d (1 : Poly E) (after 3)
abbrev sep (R : Driver E) := R.den
abbrev num (d : Derivation ℤ E E) (R : Driver E) := R.top d
abbrev last (R : Driver E) := pderiv 3 (sep R)
def field (d : Derivation ℤ E E) (R : Driver E) (j : J) :=
  sep R * after 3 j - if j = 3 then num d R else 0
abbrev vel (d : Derivation ℤ E E) (R : Driver E) := dr d (sep R) (field d R)
def mover (d : Derivation ℤ E E) (R : Driver E) : Motion E J where
  D := sep R * sep R
  R := vel d R (sep R) + vel d R (sep R)
  v := fun j => sep R * field d R j
  value := 0
abbrev deriv (d : Derivation ℤ E E) (R : Driver E) := (mover d R).differential d

def implicitDriver (P : Poly E) : Driver E := ⟨pderiv 3 P, fun d => shift3 d P⟩

theorem implicit_mover (d : Derivation ℤ E E) (P : Poly E) :
    mover d (implicitDriver P) = scalarMotion d P := by
  have he : field d (implicitDriver P) = Implicit.W d (after 3) P 3 := by
    funext i
    by_cases h : i=3 <;> simp [field,implicitDriver,Implicit.W,h,num,sep,shift3]
  simp only [mover,vel,he,scalarMotion,Implicit.motion,Implicit.delta]
  rfl

/-- e is the denominator exponent. The next three indices bound the
vertical cost, ordinary degree and derivative index, respectively. -/
inductive Piece (d : Derivation ℤ E E) (R : Driver E) (a w : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Poly E → Prop
  | base {o t : ℕ} {P : Poly E} (ho : WeightCap (fun _ => 1) o P)
      (ht : WeightCap Fin.val t P) : Piece d R a w 0 0 o t P
  | unitD : Piece d R a w 1 0 0 0 (sep R)
  | slotW : Piece d R a w 1 2 1 4 (num d R)
  | slotV : Piece d R a w 1 1 a w (last R * num d R)
  | zero {e h g k : ℕ} : Piece d R a w e h g k 0
  | sub {e h g k : ℕ} {P Q : Poly E} (hp : Piece d R a w e h g k P)
      (hq : Piece d R a w e h g k Q) : Piece d R a w e h g k (P-Q)
  | mul {e h g k i j o t : ℕ} {P Q : Poly E} (hp : Piece d R a w e h g k P)
      (hq : Piece d R a w i j o t Q) : Piece d R a w (e+i) (h+j) (g+o) (k+t) (P*Q)
  | mono {e h g k i o t : ℕ} {P : Poly E} (hp : Piece d R a w e h g k P)
      (hh : h ≤ i) (hg : g ≤ o) (hk : k ≤ t) : Piece d R a w e i o t P

namespace Piece
theorem fit (hp : Piece d R a w e h g k F) (he : e = i) (hh : h ≤ h') (hg : g ≤ g')
    (hk : k ≤ k') : Piece d R a w i h' g' k' F := he ▸ hp.mono hh hg hk

theorem add (hp : Piece d R a w e h g k F) (hq : Piece d R a w e h g k G) :
    Piece d R a w e h g k (F+G) := by
  simpa only [zero_sub, sub_neg_eq_add] using hp.sub (zero.sub hq)

theorem scal (hp : Piece d R a w e h g k F) (c : E) :
    Piece d R a w e h g k (C c * F) := by
  simpa only [Nat.zero_add] using
    (Piece.base (d:=d) (R:=R) (a:=a) (w:=w) (WeightCap.const c) (WeightCap.const c)).mul hp

theorem sum {ι : Type} {s : Finset ι} {f : ι → Poly E}
    (hf : ∀ i ∈ s, Piece d R a w e h g k (f i)) :
    Piece d R a w e h g k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Piece d R a w e h g k 0)
  | @insert x s hx ih =>
    rw [sum_insert hx]
    exact (hf x (mem_insert_self ..)).add (ih fun y hy => hf y (mem_insert_of_mem hy))

end Piece

/-- a = floor(s/2), w = ceil(v/2) are sufficient. -/
structure Data (R : Driver E) (a w : ℕ) : Prop where
  ha : 1 ≤ a
  hw : 4 ≤ w
  sep_bounds : WeightCap (fun _ => 1) a (sep R) ∧ WeightCap Fin.val (w-1) (sep R)
  num_bounds : ∀ d, WeightCap (fun _ => 1) (a+1) (num d R) ∧ WeightCap Fin.val (w+3) (num d R)

theorem from_law {P : Poly E} {b u s v : ℕ} (hr : Law P 3 b u) (hb : 2*(b-1) ≤ s)
    (hu : 2*(u-3)+1 ≤ v) (hs : 76 ≤ s) (hv : v=50 ∨ v=76 ∨ 95 ≤ v) :
    Data (implicitDriver P) (s/2) ((v+1)/2) := by
  have ho : WeightCap (fun _ => 1) (s/2+1) P :=
    WeightCap.of_total (hr.ordinary.trans (by omega))
  have hi : WeightCap Fin.val ((v+1)/2+2) P := hr.index.mono (by omega)
  refine ⟨by omega,by omega,⟨(ho.pd 3).mono (by omega),(hi.pd 3).mono ?_⟩,fun d => ?_⟩
  · change (v+1)/2+2-3 ≤ (v+1)/2-1
    omega
  exact ⟨dr_cap (n:=s/2+1) (c:=0) d _ _ WeightCap.one (after_one 3) ho,
    dr_cap (n:=(v+1)/2+2) (c:=1) d _ _ (WeightCap.one.mono (by decide : 0 ≤ 1)) (after_index 3) hi⟩

theorem scaled (d : Derivation ℤ E E) (R : Driver E) (F : Poly E) :
    deriv d R F = sep R * vel d R F := by
  unfold deriv Motion.differential vel
  rw [dr_apply,dr_apply d (sep R) (field d R) F]
  simp only [mover,mul_assoc,mul_add,mul_sum]

theorem split_vel (d : Derivation ℤ E E) (R : Driver E) (F : Poly E) :
    vel d R F = sep R * shift3 d F - num d R * pderiv 3 F := by
  rw [vel,shift3,dr_apply,dr_apply d 1 (after 3) F,one_mul,mul_add,mul_sum]
  simp only [field,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
    mem_univ,if_true,mul_assoc]
  ring

namespace Data
variable (z : Data R a w)
include z

theorem shift {o t : ℕ} (ho : WeightCap (fun _ => 1) o F) (ht : WeightCap Fin.val t F) :
    Piece d R a w 0 0 o (t+1) (shift3 d F) :=
  .base (dr_cap d _ _ WeightCap.one (after_one 3) ho)
    (dr_cap d _ _ (WeightCap.one.mono (by decide : 0 ≤ 1)) (after_index 3) ht)

theorem base_vel {o t : ℕ} (ho : WeightCap (fun _ => 1) o F) (ht : WeightCap Fin.val t F) :
    Piece d R a w 0 0 (o+a) (t+w) (vel d R F) := by
  refine .base (dr_cap d _ _ z.sep_bounds.1 ?_ ho)
    (dr_cap d _ _ (z.sep_bounds.2.mono (Nat.sub_le w 1)) ?_ ht)
  · intro i
    unfold field
    apply WeightCap.sub
    · exact (z.sep_bounds.1.mul (after_one 3 i)).mono (by omega)
    split
    · exact (z.num_bounds d).1.mono (by omega)
    · exact WeightCap.zero
  · intro i
    unfold field
    apply WeightCap.sub
    · have := z.hw
      exact (z.sep_bounds.2.mul (after_index 3 i)).mono (by omega)
    split
    · subst i
      exact (z.num_bounds d).2.mono (by change w+3 ≤ 3+w;omega)
    · exact WeightCap.zero

theorem last_bounds : WeightCap (fun _ => 1) (a-1) (last R) ∧
    WeightCap Fin.val (w-4) (last R) :=
  ⟨z.sep_bounds.1.pd 3,(z.sep_bounds.2.pd 3).mono (by
    change w-1-3 ≤ w-4
    omega)⟩

theorem num_last (d : Derivation ℤ E E) :
    Piece d R a w 0 0 a w (pderiv 3 (num d R)) :=
  .base (((z.num_bounds d).1.pd 3).mono (by omega))
    (((z.num_bounds d).2.pd 3).mono (by change w+3-3 ≤ w;omega))

theorem rate (d : Derivation ℤ E E) :
    Piece d R a w 1 1 a w (vel d R (sep R)) := by
  rw [split_vel,mul_comm (num d R)]
  refine Piece.sub ?_ Piece.slotV
  have hw := z.hw
  exact (Piece.unitD.mul (z.shift z.sep_bounds.1 z.sep_bounds.2)).mono
    (by decide) (by omega) (by omega)

theorem riseW (d : Derivation ℤ E E) :
    Piece d R a w (1+1) (2+1) (1+a) (4+w) (deriv d R (num d R)) := by
  rw [scaled,split_vel,mul_sub]
  have H := z.shift (d:=d) (z.num_bounds d).1 (z.num_bounds d).2
  exact ((Piece.unitD.mul (Piece.unitD.mul H)).mono (by decide) (by omega) (by omega)).sub
    ((Piece.unitD.mul (Piece.slotW.mul (z.num_last d))).mono (by decide) (by omega) (by omega))

theorem riseV (d : Derivation ℤ E E) :
    Piece d R a w (1+1) (1+1) (a+a) (w+w) (deriv d R (last R * num d R)) := by
  have ha := z.ha
  have hw := z.hw
  have hl : Piece d R a w 0 0 (a-1) (w-4) (last R) := .base z.last_bounds.1 z.last_bounds.2
  have H := z.shift (d:=d) (z.num_bounds d).1 (z.num_bounds d).2
  have h₁ := Piece.unitD.mul ((z.base_vel (d:=d) z.last_bounds.1 z.last_bounds.2).mul Piece.slotW)
  have h₂ := hl.mul (Piece.unitD.mul (Piece.unitD.mul H))
  have h₃ := Piece.unitD.mul (Piece.slotV.mul (z.num_last d))
  have he : deriv d R (last R * num d R) =
      sep R * (vel d R (last R) * num d R) +
      (last R * (sep R * (sep R * shift3 d (num d R))) -
        sep R * ((last R * num d R) * pderiv 3 (num d R))) := by
    rw [scaled,Derivation.leibniz,split_vel d R (num d R)]
    simp only [smul_eq_mul]
    ring
  rw [he]
  exact (h₁.mono (by decide) (by omega) (by omega)).add
    ((h₂.mono (by decide) (by omega) (by omega)).sub
      (h₃.mono (by decide) (by omega) (by omega)))

end Data

namespace Piece

theorem rise (hp : Piece d R a w e h g k F) (z : Data R a w) :
    Piece d R a w (e+1) (h+1) (g+a) (k+w) (deriv d R F) := by
  induction hp with
  | base ho ht =>
    rw [scaled]
    exact (Piece.unitD.mul (z.base_vel ho ht)).mono (by decide) (by omega) (by omega)
  | unitD =>
    rw [scaled]
    exact (Piece.unitD.mul (z.rate d)).mono (by decide) (by omega) (by omega)
  | slotW => exact z.riseW d
  | slotV => exact z.riseV d
  | zero => rw [map_zero];exact .zero
  | sub _ _ ih iq => rw [map_sub];exact ih.sub iq
  | mul hp hq ih iq =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact ((hp.mul iq).fit (by omega) (by omega) (by omega) (by omega)).add
      ((hq.mul ih).fit (by omega) (by omega) (by omega) (by omega))
  | mono _ _ _ _ ih => exact ih.mono (by omega) (by omega) (by omega)

theorem iterated (hp : Piece d R a w e h g k F) (z : Data R a w) (i : ℕ) :
    Piece d R a w (e+i) (h+i) (g+i*a) (k+i*w) ((deriv d R)^[i] F) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp only [Nat.succ_mul,← Nat.add_assoc]
    exact ih.rise z

end Piece

/-- At cost n the residual ordinary and index widths are bounded by a*n
and w*n. The exponent e is tracked exactly along each matrix diagonal. -/
abbrev Section (d : Derivation ℤ E E) (R : Driver E) (a w e n : ℕ) (F : Poly E) :=
  Piece d R a w e n (n*a) (n*w) F

namespace Section
theorem mul (hp : Section d R a w e h F) (hq : Section d R a w i j G) :
    Section d R a w (e+i) (h+j) (F*G) := by
  unfold Section
  rw [add_mul,add_mul]
  exact Piece.mul hp hq

theorem pow (hp : Section d R a w e h F) (n : ℕ) :
    Section d R a w (n*e) (n*h) (F^n) := by
  induction n with
  | zero =>
    simp only [pow_zero,zero_mul,Section]
    exact Piece.base WeightCap.one WeightCap.one
  | succ n ih => rw [pow_succ,Nat.succ_mul,Nat.succ_mul];exact Section.mul ih hp

theorem prod {ι : Type} {s : Finset ι} {f : ι → Poly E} {p q : ι → ℕ}
    (hf : ∀ i ∈ s, Section d R a w (p i) (q i) (f i)) :
    Section d R a w (∑ i ∈ s, p i) (∑ i ∈ s, q i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,prod_empty,Section,zero_mul]
    exact Piece.base WeightCap.one WeightCap.one
  | @insert x s hx ih =>
    rw [sum_insert hx,sum_insert hx,prod_insert hx]
    exact Section.mul (hf x (mem_insert_self ..)) (ih fun y hy => hf y (mem_insert_of_mem hy))

theorem iterate (hp : Section d R a w e h F) (z : Data R a w) (i : ℕ) :
    Section d R a w (e+i) (h+i) ((deriv d R)^[i] F) := by
  unfold Section
  rw [add_mul,add_mul]
  exact hp.iterated z i

end Section

namespace Data
variable (z : Data R a w)
include z

theorem denom (d : Derivation ℤ E E) :
    Section d R a w 1 1 (mover d R).D := by
  have hd : Piece d R a w 0 0 a (w-1) (sep R) := .base z.sep_bounds.1 z.sep_bounds.2
  change Piece d R a w 1 1 (1*a) (1*w) (sep R * sep R)
  rw [one_mul,one_mul]
  exact (Piece.unitD.mul hd).mono (by decide) (by omega) (by omega)

theorem flow (d : Derivation ℤ E E) (i : ℕ) :
    Section d R a w i (i+1) ((mover d R).flow d i) := by
  induction i with
  | zero =>
    have ha := z.ha
    rw [Motion.flow]
    change Piece d R a w 0 1 (1*a) (1*w) (MvPolynomial.X 0)
    rw [one_mul,one_mul]
    have h₀ : Piece d R a w 0 0 1 0 (MvPolynomial.X 0) :=
      .base (WeightCap.var _) (WeightCap.var _)
    exact h₀.mono (by decide) ha (Nat.zero_le _)
  | succ i ih =>
    have ht : Section d R a w 1 1 (mover d R).R := by
      unfold Section
      rw [one_mul,one_mul]
      exact (z.rate d).add (z.rate d)
    rw [Motion.flow,Motion.step]
    have h₀ := ih.rise z
    have h₁ := Section.mul ht ih
    rw [Nat.add_comm 1 i,Nat.add_comm 1 (i+1)] at h₁
    apply Piece.scal
    refine Piece.sub ?_ (h₁.scal _)
    simp only [Nat.succ_mul] at h₀ ⊢
    exact h₀

omit z in
theorem defect_coeff {σ : Type} (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E)
    (P Q : Polynomial E) {n i : ℕ} (hi : i < n) :
    (Pine71.defect D G n P Q).coeff i =
      D^i * MvPolynomial.C (P.coeff i) -
      ∑ j ∈ antidiagonal i, (D^j.1 * MvPolynomial.C (Q.coeff j.1)) * G j.2 := by
  rw [Pine71.defect,Polynomial.ofFn_coeff_eq_val_of_lt _ hi]

theorem defect (d : Derivation ℤ E E) (P Q : Polynomial E) {n i : ℕ} (hi : i < n) :
    Section d R a w i (i+1)
      ((Pine71.defect (mover d R).D ((mover d R).flow d) n P Q).coeff i) := by
  rw [defect_coeff _ _ _ _ hi]
  have hd (j : ℕ) (c : E) : Section d R a w j j ((mover d R).D^j * C c) := by
    rw [mul_comm]
    have hh := Section.pow (z.denom d) j
    rw [mul_one] at hh
    exact hh.scal _
  refine Piece.sub ?_ (Piece.sum (fun j hj => ?_))
  · have hb := hd i (P.coeff i)
    simp only [Nat.succ_mul]
    exact hb.mono (by omega) (by omega) (by omega)
  · have he : j.1+j.2=i := mem_antidiagonal.mp hj
    have hh := Section.mul (hd j.1 (Q.coeff j.1)) (z.flow d j.2)
    rw [← Nat.add_assoc,he] at hh
    exact hh
end Data

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {V W : Polynomial (Poly E)}
  {n r x y : ℕ}

def Entry (d : Derivation ℤ E E) (R : Driver E) (a w i j : ℕ) (F : Poly E) :=
  F ≠ 0 → j ≤ i ∧ Section d R a w (i-j) (i-j+1) F

theorem det {M : Matrix I I (Poly E)} (u v : I → ℕ)
    (hp : ∀ i j, Entry d R a w (u i) (v j) (M i j))
    (hu : (∑ i,u i) = r + ∑ i,v i) :
    Section d R a w r (r+Fintype.card I) M.det := by
  rw [Matrix.det_apply']
  refine Piece.sum fun π _ => ?_
  rw [←map_intCast (MvPolynomial.C (σ:=J) (R:=E))]
  refine Piece.scal ?_ _
  by_cases he : ∏ i, M (π i) i = 0
  · rw [he];exact Piece.zero
  have hc (i : I) := hp (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
  have hu' : (∑ i,(u (π i)-v i))+(∑ i,v i) = r + ∑ i,v i := by
    rw [←sum_add_distrib]
    simp_rw [fun i => Nat.sub_add_cancel (hc i).1]
    rwa [Equiv.sum_comp π u]
  have hv : (∑ i,(u (π i)-v i)) = r := by omega
  have hm := Section.prod (p:=fun i => u (π i)-v i) (q:=fun i => u (π i)-v i+1)
    (s:=univ) (f:=fun i => M (π i) i) (fun i _ => (hc i).2)
  rw [sum_add_distrib,hv,sum_const,card_univ,smul_eq_mul,mul_one] at hm
  exact hm

theorem price_shift (hV : ∀ i < n, Section d R a w i (i+1) (V.coeff i)) (hi : i < n) :
    Entry d R a w i j ((V*Polynomial.X^j).coeff i) := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs with hj
  · exact fun _ => ⟨hj,hV _ (by omega)⟩
  exact fun hn => (hn rfl).elim

theorem row (hV : ∀ i < n, Section d R a w i (i+1) (V.coeff i))
    (hW : ∀ i < n, Section d R a w i (i+1) (W.coeff i)) (hi : i < n) (j : Col x y) :
    Entry d R a w i (index j) (shiftRow V W i j) := by
  cases j with
  | inl j => exact price_shift hV hi
  | inr j => exact price_shift hW hi

theorem square_bound (hV : ∀ i < n, Section d R a w i (i+1) (V.coeff i))
    (hW : ∀ i < n, Section d R a w i (i+1) (W.coeff i)) (hy : y ≤ x) (hn : 2*x ≤ n) :
    Section d R a w (x*x-y*y) (x*x-y*y+2*x) (square V W (x+y) (x-y)).det := by
  have hcard : Fintype.card (Col (x+y) (x-y)) = 2*x := by
    unfold Col
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  have hc := det (M:=square V W (x+y) (x-y)) (fun i => (finSumFinEquiv i).val)
    index (fun i j => row hV hW ((finSumFinEquiv i).isLt.trans_le (by omega)) j)
    (r:=x*x-y*y) (by
      rw [Equiv.sum_comp finSumFinEquiv Fin.val]
      exact (square_identity hy).trans (add_comm _ _))
  rwa [hcard] at hc

variable {f : Family} {basis : f.Basis} {ι : K →+* E} {u : E} {q : Rate}

theorem Data.check (z : Data R a w) (d : Derivation ℤ E E) (basis : f.Basis)
    (ι : K →+* E) (u : E) (hq : q.Valid basis.d) (hn : 2*q.x ≤ n) :
    Section d R a w (q.x*q.x-basis.d*basis.d) (q.wt basis.d)
      ((mover d R).check d basis ι u n q.x) := by
  have hd : basis.d ≤ q.x := by
    obtain ⟨hl,hx,_⟩ := hq.bounds
    omega
  have he : q.wt basis.d = q.x*q.x-basis.d*basis.d+2*q.x := by
    unfold Rate.wt
    have := Nat.mul_le_mul hd hd
    omega
  rw [he]
  unfold Motion.check Family.Basis.sourceL Family.Basis.sourceR
  exact square_bound (fun _ hi => z.defect d _ _ hi) (fun _ hi => z.defect d _ _ hi) hd hn

theorem Data.persist (z : Data R a w) (d : Derivation ℤ E E) (basis : f.Basis)
    (ι : K →+* E) (u : E) (hq : q.Valid basis.d) (hn : 2*q.x ≤ n) (i : ℕ) :
    Section d R a w (q.x*q.x-basis.d*basis.d+i) (q.wt basis.d+i)
      ((deriv d R)^[i] ((mover d R).check d basis ι u n q.x)) :=
  Section.iterate (z.check d basis ι u hq hn) z i

end Pine71.Pole
end


/-! Normal forms and the chart on D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Pine71.Pole
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J

variable {E : Type} [Field E] {d : Derivation ℤ E E} {R : Driver E} {F G : Poly E}
  {a w e h g k i j o t r n m : ℕ}

/-- The span of products D^i A^r (S A)^j F. The three resource
inequalities are independent. -/
inductive Span (d : Derivation ℤ E E) (R : Driver E) (a w e h g k : ℕ) : Poly E → Prop
  | term (i r j o t : ℕ) (F : Poly E)
      (ho : WeightCap (fun _ => 1) o F) (ht : WeightCap Fin.val t F)
      (he : i+r+j = e) (hh : 2*r+j ≤ h) (hg : o+r+j*a ≤ g) (hk : t+4*r+j*w ≤ k) :
      Span d R a w e h g k (sep R ^ i * num d R ^ r * (last R * num d R) ^ j * F)
  | sub {F G : Poly E} (hf : Span d R a w e h g k F) (hg : Span d R a w e h g k G) :
      Span d R a w e h g k (F-G)

namespace Span
theorem mono (hf : Span d R a w e h g k F) (hh : h ≤ i) (hg : g ≤ j) (hk : k ≤ t) :
    Span d R a w e i j t F := by
  induction hf with
  | term _ _ _ _ _ _ ho ht he hx hy hz =>
    exact .term _ _ _ _ _ _ ho ht he (hx.trans hh) (hy.trans hg) (hz.trans hk)
  | sub _ _ ih iq => exact ih.sub iq

theorem mul_term (hf : Span d R a w e h g k F) {p q s u v b c : ℕ}
    (ho : WeightCap (fun _ => 1) o G) (ht : WeightCap Fin.val t G)
    (he : p+q+s = u) (hh : 2*q+s ≤ v) (hg : o+q+s*a ≤ b) (hk : t+4*q+s*w ≤ c) :
    Span d R a w (e+u) (h+v) (g+b) (k+c)
      (F * (sep R ^ p * num d R ^ q * (last R * num d R) ^ s * G)) := by
  induction hf with
  | term i r j o' t' H ho' ht' he' hh' hg' hk' =>
    have hz : Span d R a w (e+u) (h+v) (g+b) (k+c)
        (sep R ^ (i+p) * num d R ^ (r+q) * (last R * num d R) ^ (j+s) * (H*G)) :=
      .term _ _ _ _ _ _ (ho'.mul ho) (ht'.mul ht) (by omega) (by omega)
        (by rw [add_mul];omega) (by rw [add_mul];omega)
    rw [pow_add,pow_add,pow_add] at hz
    convert hz using 1
    ring
  | sub _ _ ih iq => rw [sub_mul];exact ih.sub iq

theorem mul (hf : Span d R a w e h g k F) (hg : Span d R a w i j o t G) :
    Span d R a w (e+i) (h+j) (g+o) (k+t) (F*G) := by
  induction hg with
  | term p q s _ _ _ ho ht he hh hg hk => exact hf.mul_term ho ht he hh hg hk
  | sub _ _ ih iq => rw [mul_sub];exact ih.sub iq

end Span

theorem Piece.normal (hf : Piece d R a w e h g k F) : Span d R a w e h g k F := by
  induction hf with
  | @base g k F ho ht =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=0) (h:=0)
      (g:=g) (k:=k) 0 0 0 _ _ _ ho ht rfl le_rfl
      (by simp) (by simp) : Span d R a w 0 0 _ _ _)
  | unitD =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=0) (g:=0) (k:=0)
      1 0 0 0 0 1 WeightCap.one WeightCap.one rfl (by decide) (by simp) (by simp))
  | slotW =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=2) (g:=1) (k:=4)
      0 1 0 0 0 1 WeightCap.one WeightCap.one rfl (by decide) (by simp) (by simp))
  | slotV =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=1) (g:=a) (k:=w)
      0 0 1 0 0 1 WeightCap.one WeightCap.one rfl (by decide) (by simp) (by simp))
  | @zero e h g k =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=e) (h:=h) (g:=g) (k:=k)
      e 0 0 0 0 0 WeightCap.zero WeightCap.zero (by omega) (by omega) (by simp) (by simp))
  | sub _ _ ih iq => exact ih.sub iq
  | mul _ _ ih iq => exact ih.mul iq
  | mono _ hh hg hk ih => exact ih.mono hh hg hk

section Lift
variable {σ τ : Type} {B : Embedding E σ τ} {P Q : MvPolynomial σ E}

theorem lifts_mono (hp : B.lifts P i) (he : i ≤ j) : B.lifts P j := by
  obtain ⟨g,hg,h⟩ := hp
  exact ⟨g,hg.trans he,h⟩

theorem lifts_mul (hp : B.lifts P i) (hq : B.lifts Q j) : B.lifts (P*Q) (i+j) := by
  obtain ⟨g,hg,h⟩ := hp
  obtain ⟨f,hf,h'⟩ := hq
  exact ⟨g*f,(totalDegree_mul ..).trans (Nat.add_le_add hg hf),by rw [map_mul,h,h']⟩

theorem lifts_sub (hp : B.lifts P i) (hq : B.lifts Q i) : B.lifts (P-Q) i := by
  obtain ⟨g,hg,h⟩ := hp
  obtain ⟨f,hf,h'⟩ := hq
  exact ⟨g-f,(totalDegree_sub ..).trans (max_le hg hf),by rw [map_sub,h,h']⟩

end Lift

variable (B : Box J)
local notation "Y" => Option J

/-- One block costs 500*l. In the lower half of the polygon W and
the old chart can be used independently. The other slots are powers of V. -/
abbrev Slots (l : ℕ) := (B.Exps 253 × Fin (250*l+1)) ⊕ Fin (500*l+1)

abbrev inc (E : Type) [Field E] : Poly E →ₐ[E] MvPolynomial Y E :=
  rename (some : J → Y)

abbrev W (E : Type) [Field E] : MvPolynomial Y E := MvPolynomial.X none

abbrev V (R : Driver E) := inc E (last R) * W E

def flat (B : Box J) : B.Exps 253 := ⟨0,by simp [Box.mem,inside]⟩

def origin (B : Box J) (i : J) : B.Exps 253 := ⟨Finsupp.single i 1,by
  rw [Box.mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul]
  exact ⟨(B.first i).trans (by omega),(B.second i).trans (by omega)⟩⟩

def tile (l : ℕ) (R : Driver E) : Slots B l → MvPolynomial Y E
  | .inl (x,i) => inc E (monomial x.val 1) * W E ^ i.val
  | .inr j => V R ^ j.val

def chart {l : ℕ} (hl : 0 < l) (R : Driver E) : Embedding E Y (Slots B l) where
  tile := aeval (tile B l R)
  slot
    | .some i => .inl (origin B i,0)
    | .none => .inl (flat B,⟨1,by omega⟩)
  unit := by
    intro i
    cases i with
    | none => simp [tile,flat,monomial_zero',W]
    | some i =>
      rw [aeval_X]
      change inc E (MvPolynomial.X i) * W E ^ 0 = _
      simp [inc]

theorem split_box {x : J →₀ ℕ} (hx : B.mem (n+m) x) :
    ∃ u v, x=u+v ∧ B.mem n u ∧ B.mem m v := by
  induction m generalizing x with
  | zero => exact ⟨x,0,by simp,hx,by simp [Box.mem,inside]⟩
  | succ m ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := B.split hx
    obtain ⟨u',v',rfl,hu',hv'⟩ := ih hu
    refine ⟨u',v'+v,by rw [add_assoc],hu',?_⟩
    unfold Box.mem inside at hv' ⊢
    rw [map_add,map_add,Nat.mul_succ,Nat.mul_succ]
    exact ⟨Nat.add_le_add hv'.1 (by simpa using hv.1),Nat.add_le_add hv'.2 (by simpa using hv.2)⟩

variable {l : ℕ}

theorem chart_mono (hl : 0 < l) {x : J →₀ ℕ} (hx : B.mem (253*n) x)
    (hr : r ≤ 250*l*n) (c : E) :
    (chart B hl R).lifts (inc E (monomial x c) * W E ^ r) n := by
  induction n generalizing x r with
  | zero =>
    have he : x=0 := (Finsupp.degree_eq_zero_iff _).mp
      (Nat.eq_zero_of_le_zero (by simpa using B.degree hx))
    have hr' : r=0 := by omega
    subst x r
    rw [monomial_zero',pow_zero,mul_one]
    exact ⟨C c,by simp,((chart B hl R).tile.commutes c).trans ((inc E).commutes c).symm⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hx hr
    obtain ⟨u,v,rfl,hu,hv⟩ := split_box B hx
    let k := min r (250*l)
    have hk : k ≤ r := min_le_left _ _
    have hk' : k ≤ 250*l := min_le_right _ _
    obtain ⟨P,hP,he⟩ := ih hu (show r-k ≤ 250*l*n by unfold k;omega)
    let I : Slots B l := .inl (⟨v,hv⟩,⟨k,by omega⟩)
    refine ⟨P * MvPolynomial.X I,(totalDegree_mul ..).trans
      (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
    rw [map_mul,he]
    have hi : (chart B hl R).tile (MvPolynomial.X I) =
        inc E (monomial v 1) * W E ^ k := by
      unfold chart
      rw [aeval_X]
      rfl
    rw [hi,mul_mul_mul_comm,←map_mul,monomial_mul_monomial,mul_one,←pow_add,Nat.sub_add_cancel hk]

theorem chart_base (hl : 0 < l) (hs : WeightCap B.S (B.a*(253*n)) F)
    (ht : WeightCap B.T (B.b*(253*n)) F) (hr : r ≤ 250*l*n) :
    (chart B hl R).lifts (inc E F * W E ^ r) n := by
  choose P hP he using fun x : ↥F.support =>
    chart_mono B (R:=R) hl (n:=n) (x:=x.val) ⟨hs x.val x.property,ht x.val x.property⟩
      hr (F.coeff x.val)
  refine ⟨∑ x, P x,totalDegree_finsetSum_le fun i _ => hP i,?_⟩
  rw [map_sum]
  simp_rw [he]
  rw [←sum_mul,←map_sum]
  exact congrArg (fun y => inc E y * W E ^ r)
    ((sum_attach F.support (fun x => monomial x (F.coeff x))).trans (as_sum F).symm)

theorem chart_high (hl : 0 < l) (hj : j ≤ 500*l*n) :
    (chart B hl R).lifts (V R ^ j) n := by
  induction n generalizing j with
  | zero =>
    rw [show j = 0 by omega,pow_zero]
    exact ⟨1,by simp,map_one _⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hj
    let k := min j (500*l)
    have hk : k ≤ j := min_le_left _ _
    have hk' : k ≤ 500*l := min_le_right _ _
    obtain ⟨P,hP,he⟩ := ih (show j-k ≤ 500*l*n by unfold k;omega)
    let I : Slots B l := .inr ⟨k,by omega⟩
    refine ⟨P * MvPolynomial.X I,(totalDegree_mul ..).trans
      (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
    have hi : (chart B hl R).tile (MvPolynomial.X I) = V R ^ k := by
      unfold chart
      rw [aeval_X]
      rfl
    rw [map_mul,he,hi,←pow_add,Nat.sub_add_cancel hk]

theorem pack (hl : 0 < l) (hj : 2*r+j ≤ n*(500*l)) :
    ∃ u v, u+v ≤ n+1 ∧ r ≤ 250*l*u ∧ j ≤ 500*l*v ∧ n*(500*l)-j ≤ 500*l*u := by
  let k := j / (500*l)
  have h : 0 < 500*l := by omega
  have hk : 500*l*k ≤ j := Nat.mul_div_le _ _
  have hk' : j < 500*l*(k+1) := Nat.lt_mul_div_succ _ h
  have hkn : k ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ h
    rw [mul_comm _ n]
    omega
  have hh : 500*l*(n-k)+500*l*k = n*(500*l) := by
    rw [←mul_add,Nat.sub_add_cancel hkn,mul_comm]
  have hu : 2*(250*l*(n-k)) = 500*l*(n-k) := by ring
  exact ⟨n-k,k+1,by omega,by omega,by omega,by omega⟩

theorem fits_limit {x : ℕ} (ha : 500*l*a ≤ 253*x)
    (hg : g+j*a ≤ n*(500*l)*a) (hu : n*(500*l)-j ≤ 500*l*o) :
    g ≤ x*(253*o) := by
  have h : n*(500*l) ≤ 500*l*o+j := by omega
  have ht := Nat.mul_le_mul_right a h
  rw [add_mul,mul_right_comm (500*l) o a] at ht
  have hz := Nat.mul_le_mul_right o ha
  rw [mul_comm 253 x,mul_assoc x] at hz
  omega

/-- Termwise graph lifting. The quotient map can take values in any
commutative ring satisfying the graph equation. -/
theorem section_lift {s v : ℕ} (hs : Speeds B l s v)
    (ha : 500*l*a ≤ 253*B.a) (hw : 500*l*w ≤ 253*B.b)
    {U : Type} [CommRing U] (φ : MvPolynomial Y E →+* U)
    (hW : φ (inc E (sep R)) * φ (W E) = φ (inc E (num d R)))
    (hf : Section d R a w e (n*(500*l)) F) :
    ∃ P, (chart B hs.pos R).lifts P (n+1) ∧
      φ (inc E F) = φ (inc E (sep R)) ^ e * φ P := by
  have hh := hf.normal
  clear hf
  induction hh with
  | term i r j o t G ho ht he hv hg hk =>
    obtain ⟨p,q,hpq,hr,hj,hwidth⟩ := pack hs.pos hv
    have hz : WeightCap B.S (B.a*(253*p)) G := by
      rw [hs.first]
      exact ho.mono (fits_limit ha (by omega) hwidth)
    have hy : WeightCap B.T (B.b*(253*p)) G := by
      rw [hs.second]
      exact ht.mono (fits_limit hw (by omega) hwidth)
    refine ⟨(inc E G * W E ^ r) * V R ^ j, lifts_mono
      (lifts_mul (chart_base B hs.pos hz hy hr) (chart_high B hs.pos hj)) hpq,?_⟩
    rw [←he]
    simp only [V,map_mul,map_pow,←hW,pow_add,mul_pow]
    ring
  | sub _ _ ih iq =>
    obtain ⟨P,hp,he⟩ := ih
    obtain ⟨Q,hq,he'⟩ := iq
    exact ⟨P-Q,lifts_sub hp hq,by rw [map_sub,map_sub,map_sub,he,he',mul_sub]⟩

theorem scaled_lift {s v : ℕ} (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=50 ∨ v=76 ∨ 95 ≤ v)
    {U : Type} [CommRing U] (φ : MvPolynomial Y E →+* U)
    (hW : φ (inc E (sep R)) * φ (W E) = φ (inc E (num d R)))
    (hf : Section d R (s/2) ((v+1)/2) e n F) :
    ∃ P, (chart B hs.pos R).lifts P (n+1) ∧
      φ (inc E (F^(500*l))) = φ (inc E (sep R)) ^ ((500*l)*e) * φ P := by
  have hp := Section.pow hf (500*l)
  rw [mul_comm (500*l) n] at hp
  refine section_lift B hs ?_ ?_ φ hW hp
  · rw [mul_comm 500 l,mul_assoc]
    exact (Nat.mul_le_mul_left l (show 500*(s/2) ≤ 253*s by omega)).trans
      (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hs.horizontal)
  · rw [mul_comm 500 l,mul_assoc]
    exact (Nat.mul_le_mul_left l (show 500*((v+1)/2) ≤ 253*v by omega)).trans
      (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hs.vertical)

end Pine71.Pole
end


/-! Projection of the regular graph to its four original coordinates.
The fifth coordinate is W = A / D. All comparisons below take place on
the open set D ≠ 0. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical

local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable {E : Type} [Field E] {F D A : Poly E} {f : Ext E}
  {P : Ideal (Poly E)} {Q : Ideal (Ext E)} {x : J → E} {n k : ℕ}

theorem degree_induct {σ : Type} (T : ℕ → MvPolynomial σ E → Prop)
    (c : ∀ n a, T n (C a)) (add : ∀ n p q, T n p → T n q → T n (p+q))
    (step : ∀ n p i, T n p → T (n+1) (p*MvPolynomial.X i))
    {p : MvPolynomial σ E} (hp : p.totalDegree ≤ n) : T n p := by
  have mono (m : σ →₀ ℕ) (a : E) (h : m.degree ≤ n) : T n (monomial m a) := by
    clear hp
    induction n generalizing m with
    | zero =>
      have hm := (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h)
      rw [hm,monomial_zero']
      exact c _ _
    | succ n ih =>
      by_cases hm : m=0
      · rw [hm,monomial_zero'];exact c _ _
      obtain ⟨i,hi⟩ : ∃ i,m i ≠ 0 := by
        by_contra! h'
        exact hm (by ext i;exact h' i)
      let u := m - Finsupp.single i 1
      have he : m = u + Finsupp.single i 1 := by
        ext j
        by_cases hj : i=j
        · subst j
          simp [u];omega
        simp [u,Finsupp.single_apply,hj]
      rw [he,map_add,Finsupp.degree_single] at h
      rw [he,monomial_add_single,pow_one]
      exact step n _ _ (ih u (by omega))
  have hs (s : Finset (σ →₀ ℕ)) (hh : s ⊆ p.support) :
      T n (∑ m ∈ s,monomial m (p.coeff m)) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty];simpa using c n 0
    | @insert m s hm ih =>
      rw [sum_insert hm]
      exact add n _ _ (mono m _ ((le_totalDegree (hh (mem_insert_self ..))).trans hp))
        (ih fun _ hx => hh (mem_insert_of_mem hx))
  exact (as_sum p).symm ▸ hs p.support le_rfl

def base (Q : Ideal (Ext E)) : Ideal (Poly E) := Ideal.comap (inc E) Q

def inclusion (Q : Ideal (Ext E)) : Poly E ⧸ base Q →ₐ[E] Ext E ⧸ Q :=
  Ideal.quotientMapₐ _ (inc E) le_rfl

theorem inclusion_inj (Q : Ideal (Ext E)) : Function.Injective (inclusion Q) := by
  intro x y h
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk Q (inc E a) = Ideal.Quotient.mk Q (inc E b) at h
  rw [Ideal.Quotient.eq,←map_sub] at h
  exact Ideal.Quotient.eq.mpr h

def eqn (D A : Poly E) := inc E D * W E - inc E A

def liftPoint (D A : Poly E) (x : J → E) : Y → E
  | some i => x i
  | none => eval x A / eval x D

theorem inc_eval (y : Y → E) (F : Poly E) :
    eval y (inc E F) = eval (y ∘ some) F := by
  simp [inc,eval_rename]

theorem inc_thick {y : Y → E} (hf : F ∈ thick (y ∘ some) n) :
    inc E F ∈ thick y n := by
  have h : Ideal.map (inc E) (thick (y ∘ some) 1) ≤ thick y 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro G hG
    change inc E G ∈ thick y 1
    rw [thick_one,aeval_eq_eval,inc_eval,←aeval_eq_eval]
    exact thick_one.mp hG
  have he : Ideal.map (inc E) (thick (y ∘ some) n) ≤ thick y n := by
    rw [thick_eq_pow,thick_eq_pow y,Ideal.map_pow]
    exact Ideal.pow_right_mono h _
  exact he (Ideal.mem_map_of_mem _ hf)

theorem graph_exists (hp : P.IsPrime) (hs : D ∉ P) (A : Poly E) :
    ∃ Q : Ideal (Ext E), Q.IsPrime ∧ base Q = P ∧ eqn D A ∈ Q := by
  obtain ⟨K,inst,φ,rfl⟩ := prime_map hp
  let v : Y → K := fun i => Option.elim i (φ A / φ D) (fun j => φ (MvPolynomial.X j))
  let ψ : Ext E →+* K := eval₂Hom (φ.comp MvPolynomial.C) v
  have he : ψ.comp (inc E).toRingHom = φ := by
    ext
    · simp [ψ,inc]
    · simp [ψ,inc,v,eval₂Hom_X']
  have hf (p : Poly E) : ψ (inc E p) = φ p := DFunLike.congr_fun he p
  refine ⟨RingHom.ker ψ,RingHom.ker_isPrime _,?_,?_⟩
  · ext p
    change ψ (inc E p) = 0 ↔ φ p = 0
    rw [hf]
  change ψ (eqn D A) = 0
  have hd : φ D ≠ 0 := hs
  have hw : ψ (W E) = φ A / φ D := by simp [ψ,v,W,eval₂Hom_X']
  rw [eqn,map_sub,map_mul,hf,hf,hw,mul_div_cancel₀ _ hd,sub_self]

theorem graph_clear (D A : Poly E) (hd : D.totalDegree+1 ≤ k) (ha : A.totalDegree ≤ k)
    (hf : f.totalDegree ≤ n) :
    ∃ g : Poly E, g.totalDegree ≤ n*k ∧
      inc E D ^ n * f - inc E g ∈ Ideal.span {eqn D A} := by
  let I := Ideal.span {eqn D A}
  let φ := Ideal.Quotient.mk I
  have he : φ (inc E D) * φ (W E) = φ (inc E A) := by
    rw [←map_mul]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
  have ht : ∃ g : Poly E, g.totalDegree ≤ n*k ∧
      φ (inc E D) ^ n * φ f = φ (inc E g) := by
    refine degree_induct (fun m p => ∃ g : Poly E, g.totalDegree ≤ m*k ∧
      φ (inc E D) ^ m * φ p = φ (inc E g)) ?_ ?_ ?_ hf
    · intro m c
      refine ⟨D^m*C c,(totalDegree_mul ..).trans ?_,?_⟩
      · rw [totalDegree_C,add_zero]
        exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (by omega))
      · rw [map_mul (inc E),map_pow (inc E),show inc E (C c) = C c from (inc E).commutes _,
          map_mul φ,map_pow]
    · rintro m p q ⟨g,hg,hp⟩ ⟨g',hg',hq⟩
      exact ⟨g+g',(totalDegree_add ..).trans (max_le hg hg'),
        by rw [map_add,mul_add,hp,hq,map_add,map_add]⟩
    · rintro m p i ⟨g,hg,hp⟩
      rw [Nat.succ_mul]
      cases i with
      | none =>
        refine ⟨g*A,(totalDegree_mul ..).trans (Nat.add_le_add hg ha),?_⟩
        rw [pow_succ,map_mul,mul_mul_mul_comm,hp,he,map_mul,map_mul]
      | some i =>
        refine ⟨g*(D*MvPolynomial.X i),(totalDegree_mul ..).trans
          (Nat.add_le_add hg ((totalDegree_mul ..).trans ?_)),?_⟩
        · rw [totalDegree_X];exact hd
        rw [pow_succ,map_mul,mul_mul_mul_comm,hp,map_mul (inc E),map_mul (inc E)]
        simp only [inc,rename_X,map_mul]
  obtain ⟨g,hg,heq⟩ := ht
  refine ⟨g,hg,Ideal.Quotient.eq.mp ?_⟩
  rw [map_mul,map_pow]
  exact heq

theorem lift_site (he : eqn D A ∈ Q) (hd : eval x D ≠ 0)
    (hx : x ∈ zeroLocus E (base Q)) : liftPoint D A x ∈ zeroLocus E Q := by
  let y := liftPoint D A x
  have hi : Ideal.span {eqn D A} ≤ RingHom.ker (eval y) := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,eqn,map_sub,map_mul,inc_eval,inc_eval]
    change eval x D * eval y (MvPolynomial.X none) - eval x A = 0
    rw [eval_X]
    change eval x D * (eval x A / eval x D) - eval x A = 0
    rw [mul_div_cancel₀ _ hd,sub_self]
  intro p hp
  obtain ⟨g,_,hg⟩ := graph_clear D A (k:=D.totalDegree+1+A.totalDegree)
    (by omega) (by omega) (le_refl p.totalDegree)
  have hh : g ∈ base Q := by
    have h := (Ideal.span_singleton_le_iff_mem _).mpr he hg
    have hh := Q.sub_mem (Q.mul_mem_left (inc E D ^ p.totalDegree) hp) h
    rw [sub_sub_cancel] at hh
    exact hh
  have h₀ : eval x g = 0 := by rw [←aeval_eq_eval];exact hx g hh
  have h := hi hg
  rw [RingHom.mem_ker,map_sub,map_mul,map_pow,inc_eval,inc_eval] at h
  rw [aeval_eq_eval]
  change eval x D ^ p.totalDegree * eval y p - eval x g = 0 at h
  rw [h₀,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hd)

theorem graph_dimension (hp : Q.IsPrime) (he : eqn D A ∈ Q) (hd : D ∉ base Q) :
    dim (base Q) = dim Q := by
  refine le_antisymm (natDegree_affineHilbertPolynomial_le_of_injective _ (inclusion_inj Q)) ?_
  let c := D.totalDegree+1+A.totalDegree
  letI := hp
  let δ := Ideal.Quotient.mk Q (inc E D)
  have hδ : δ ≠ 0 := fun h => hd (show inc E D ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hh (n : ℕ) : affineHilbertFunction Q n ≤ affineHilbertFunction (base Q) (n*c) := by
    let U := quotientDegreeLE Q n
    let T := quotientDegreeLE (base Q) (n*c)
    let μ := LinearMap.mulLeft E (δ^n)
    have hi : Function.Injective μ := fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ hδ) h
    have hs : U.map μ ≤ T.map (inclusion Q).toLinearMap := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hz
      obtain ⟨g,hg,h⟩ := graph_clear D A (k:=c) (by unfold c;omega) (by unfold c;omega) hp'
      refine ⟨_,mk_mem_quotientDegreeLE hg,?_⟩
      change Ideal.Quotient.mk Q (inc E g) = δ^n * Ideal.Quotient.mk Q p
      unfold δ
      rw [←map_pow,←map_mul]
      exact (Ideal.Quotient.eq.mpr ((Ideal.span_singleton_le_iff_mem _).mpr he h)).symm
    change finrank E U ≤ finrank E T
    rw [(Submodule.equivMapOfInjective μ hi U).finrank_eq,
      (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) T).finrank_eq]
    exact Submodule.finrank_mono hs
  let M := (affineHilbertPolynomial (base Q)).comp (Polynomial.X * Polynomial.C (c:ℚ))
  have ht : Tendsto (fun n : ℕ => n*c) atTop atTop := by
    exact tendsto_atTop_mono (f:=fun n : ℕ => n)
      (fun n => Nat.le_mul_of_pos_right _ (by unfold c;omega)) tendsto_id
  have hb : ∀ᶠ n : ℕ in atTop, (affineHilbertPolynomial Q).eval (n:ℚ) ≤ M.eval (n:ℚ) := by
    filter_upwards [eventually_eval_affineHilbertPolynomial Q,
      ht.eventually (eventually_eval_affineHilbertPolynomial (base Q))] with n hq hl
    unfold M
    rw [hq,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
      ←Nat.cast_mul,hl]
    exact_mod_cast hh n
  have hn := (Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg Q) hb).1
  apply hn.trans
  unfold M
  rw [Polynomial.natDegree_comp]
  have hb' : (Polynomial.X * Polynomial.C (c:ℚ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le ..).trans (by simp)
  simpa [dim] using Nat.mul_le_mul_left (affineHilbertPolynomial (base Q)).natDegree hb'

section Jets
variable {σ : Type} {U : Ideal (MvPolynomial σ E)} {y : σ → E}
    {H G : MvPolynomial σ E}

theorem inverse_jet (h : eval y H ≠ 0) (n : ℕ) :
    ∃ F, 1-H*F ∈ thick y (n+1) := by
  let c := C (σ:=σ) (eval y H)⁻¹
  have h₁ : 1-H*c ∈ thick y 1 := by
    rw [thick_one,aeval_eq_eval,map_sub,map_one,map_mul,eval_C,mul_inv_cancel₀ h,sub_self]
  induction n with
  | zero => exact ⟨c,h₁⟩
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨c+(1-H*c)*F,?_⟩
    rw [show 1-H*(c+(1-H*c)*F) = (1-H*F)*(1-H*c) by ring]
    rw [thick_eq_pow] at hF ⊢
    rw [pow_succ]
    exact Ideal.mul_mem_mul hF h₁

theorem cancel_jet (hh : eval y H ≠ 0) (hu : thick y (n+1) ≤ U)
    (hf : H*G ∈ U) : G ∈ U := by
  obtain ⟨F,hF⟩ := inverse_jet hh n
  rw [show G = F*(H*G)+G*(1-H*F) by ring]
  exact U.add_mem (U.mul_mem_left F hf) (U.mul_mem_left G (hu hF))

end Jets

def sectionAt (F : Poly E) : Embedding E J Y where
  tile := aeval (fun i => Option.elim i F MvPolynomial.X)
  slot := some
  unit := by intro i;rw [aeval_X];rfl

theorem sectionAt_inc (F G : Poly E) : (sectionAt F).tile (inc E G) = G := by
  have he : (sectionAt F).tile.comp (inc E) = AlgHom.id E (Poly E) := by
    ext i
    simp [sectionAt,inc]
  exact DFunLike.congr_fun he G

theorem approximate (hd : eval x D ≠ 0) (A : Poly E) (n : ℕ) :
    ∃ F : Poly E, (sectionAt F).image x = liftPoint D A x ∧ D*F-A ∈ thick x (n+1) := by
  obtain ⟨g,hg⟩ := inverse_jet hd n
  have he : D*(g*A)-A ∈ thick x (n+1) := by
    rw [show D*(g*A)-A = (-A)*(1-D*g) by ring]
    exact Ideal.mul_mem_left _ _ hg
  refine ⟨g*A,?_,he⟩
  have h₁ : D*(g*A)-A ∈ thick x 1 := by
    rw [thick_eq_pow] at he
    have hl := Ideal.pow_le_pow_right (I:=thick x 1) (show 1 ≤ n+1 by omega)
    rw [pow_one] at hl
    exact hl he
  rw [thick_one,aeval_eq_eval,map_sub,map_mul,sub_eq_zero] at h₁
  funext i
  cases i with
  | some i => exact (sectionAt (g*A)).value x i
  | none =>
    change eval x ((sectionAt (g*A)).tile (MvPolynomial.X none)) = eval x A / eval x D
    rw [sectionAt,aeval_X]
    exact (eq_div_iff hd).mpr ((mul_comm _ _).trans h₁)

theorem local_size (he : eqn D A ∈ Q) (hd : eval x D ≠ 0) (n : ℕ) :
    localSize Q (liftPoint D A x) n = localSize (base Q) x n := by
  obtain ⟨g,hg,hg'⟩ := approximate hd A n
  let B := sectionAt g
  let U := base Q ⊔ thick x (n+1)
  let y := liftPoint D A x
  let L := Q ⊔ thick y (n+1)
  have hEq : B.tile (eqn D A) ∈ thick x (n+1) := by
    unfold B
    rw [eqn,map_sub,map_mul,sectionAt_inc,sectionAt_inc]
    change D * aeval (fun i : Y => Option.elim i g MvPolynomial.X) (MvPolynomial.X none) - A ∈ _
    rw [aeval_X]
    exact hg'
  have hloc : L = B.pull U := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · intro p hp
      obtain ⟨q,_,h⟩ := graph_clear D A (k:=D.totalDegree+1+A.totalDegree)
        (by omega) (by omega) (le_refl p.totalDegree)
      have hq : q ∈ base Q := by
        have hh := Q.sub_mem (Q.mul_mem_left (inc E D ^ p.totalDegree) hp)
          ((Ideal.span_singleton_le_iff_mem _).mpr he h)
        rw [sub_sub_cancel] at hh
        exact hh
      have h' : B.tile (inc E D ^ p.totalDegree * p - inc E q) ∈ U := by
        have hle : Ideal.span {eqn D A} ≤ B.pull (thick x (n+1)) :=
          (Ideal.span_singleton_le_iff_mem _).mpr hEq
        exact Ideal.mem_sup_right (hle h)
      have hac (f : Poly E) : B.tile (inc E f) = f := sectionAt_inc g f
      rw [map_sub,map_mul,map_pow,hac,hac] at h'
      have h'' := U.add_mem h' (show q ∈ U from Ideal.mem_sup_left hq)
      rw [sub_add_cancel] at h''
      exact cancel_jet (H:=D ^ p.totalDegree) (by rw [map_pow];exact pow_ne_zero _ hd)
        (show thick x (n+1) ≤ U from le_sup_right) h''
    · change thick y (n+1) ≤ B.pull U
      rw [show y = B.image x from hg.symm]
      exact (B.thick_map x _).trans (Ideal.comap_mono le_sup_right)
    intro p hp
    have hi : ∀ t ∈ U, inc E t ∈ L := by
      intro t ht
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ht
      rw [map_add]
      exact L.add_mem (Ideal.mem_sup_left ha)
        (Ideal.mem_sup_right (inc_thick (y:=y) hb))
    have hw : inc E g - W E ∈ L := by
      have hm := hi _ (Ideal.mem_sup_right hg')
      rw [map_sub,map_mul] at hm
      refine cancel_jet (y:=y) (H:=inc E D) (by rw [inc_eval];exact hd)
        (show thick y (n+1) ≤ L from le_sup_right) ?_
      rw [mul_sub]
      have h₀ := L.sub_mem hm (show eqn D A ∈ L from Ideal.mem_sup_left he)
      rw [eqn,sub_sub_sub_cancel_right] at h₀
      exact h₀
    have hc : inc E (B.tile p) - p ∈ L := by
      let π := Ideal.Quotient.mkₐ E L
      have hh : π.comp ((inc E).comp B.tile) = π := by
        ext i
        cases i with
        | some i =>
          rw [AlgHom.comp_apply,AlgHom.comp_apply,show B.tile (MvPolynomial.X (some i)) =
            MvPolynomial.X i from B.unit i]
          simp [inc]
        | none =>
          rw [AlgHom.comp_apply,AlgHom.comp_apply]
          change Ideal.Quotient.mk L (inc E (aeval
            (fun i : Y => Option.elim i g MvPolynomial.X) (MvPolynomial.X none))) =
            Ideal.Quotient.mk L (W E)
          rw [aeval_X]
          exact Ideal.Quotient.eq.mpr hw
      exact Ideal.Quotient.eq.mp (DFunLike.congr_fun hh p)
    have ht := L.sub_mem (hi (B.tile p) hp) hc
    rw [sub_sub_cancel] at ht
    exact ht
  rw [←B.local_eq (base Q) x n]
  unfold localSize
  rw [B.pull_local]
  exact congrArg (fun I : Ideal (Ext E) => finrank E (Ext E ⧸ I)) hloc

end Pine71.Pole
end


/-! Filtered rank on the derivative graph. A layer with W exponent k
has the forced factor S^(2*k-m) when k is above m/2. Multiples of D in
this layer reduce to the preceding layer by D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

section Subspace
variable {E U : Type} [Field E] [CommRing U] [Algebra E U]

def times (x : U) (V : Submodule E U) := V.map (LinearMap.mul E U x)

instance times_finite {x : U} {V : Submodule E U} [FiniteDimensional E V] :
    FiniteDimensional E (times x V) := by unfold times;infer_instance

theorem times_rank [IsDomain U] {x : U} (hx : x ≠ 0) (V : Submodule E U) :
    finrank E (times x V) = finrank E V :=
  (Submodule.equivMapOfInjective (LinearMap.mul E U x)
    (fun _ _ h => mul_left_cancel₀ hx h) V).finrank_eq.symm

theorem residual_rank [IsDomain U] {D x : U} (hD : D ≠ 0)
    {V M P : Submodule E U} [FiniteDimensional E V] [FiniteDimensional E M]
    (h₁ : ∀ z ∈ P, D*z ∈ V) (h₂ : ∀ z ∈ P, x*(D*z) ∈ M) :
    finrank E (M ⊔ times x V : Submodule E U) + finrank E P ≤ finrank E M + finrank E V := by
  by_cases hx : x = 0
  · have h : times x V = ⊥ := by simp [times,hx]
    rw [h,sup_bot_eq]
    have h' : times D P ≤ V := by rintro _ ⟨z,hz,rfl⟩;exact h₁ z hz
    exact Nat.add_le_add_left ((times_rank hD P).ge.trans (Submodule.finrank_mono h')) _
  have hi : times (x*D) P ≤ M ⊓ times x V := by
    rintro _ ⟨z,hz,rfl⟩
    change x*D*z ∈ M ⊓ times x V
    rw [mul_assoc]
    exact ⟨h₂ z hz,D*z,h₁ z hz,rfl⟩
  have he := Submodule.finrank_sup_add_finrank_inf_eq M (times x V)
  have hr := Submodule.finrank_mono hi
  rw [times_rank (mul_ne_zero hx hD)] at hr
  rw [times_rank hx V] at he
  omega
end Subspace

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {R : Driver E} {D A S F : Poly E} {Q : Ideal (Ext E)} {x y : Ext E ⧸ Q}
  {s v a w l m n i j k z r t : ℕ} {B : Box J}

abbrev up (Q : Ideal (Ext E)) (F : Poly E) := Ideal.Quotient.mk Q (inc E F)
abbrev pole (Q : Ideal (Ext E)) := Ideal.Quotient.mk Q (W E)

def level (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (n : ℕ) :=
  (B.view (base Q) (B.a*n/(500*l)) (B.b*n/(500*l))).map (inclusion Q).toLinearMap

def H (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (n : ℕ) := finrank E (level B l Q n)

instance level_finite : FiniteDimensional E (level B l Q n) := by unfold level;infer_instance

theorem level_iff : x ∈ level B l Q n ↔
    ∃ f ∈ B.frame E (B.a*n/(500*l)) (B.b*n/(500*l)), up Q f = x := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨f,hf,rfl⟩ := B.mem_view.mp hu
    exact ⟨f,hf,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,B.mem_view.mpr ⟨f,hf,rfl⟩,rfl⟩

theorem H_eq : H B l Q n =
    B.size (base Q) (B.a*n/(500*l)) (B.b*n/(500*l)) :=
  (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.symm

theorem H_chart (hl : 0 < l) (B : Box J) (Q : Ideal (Ext E)) (n : ℕ) :
    H B l Q (n*(500*l)) = affineHilbertFunction ((B.chart E).pull (base Q)) n := by
  rw [H_eq,←mul_assoc B.a n,←mul_assoc B.b n, Nat.mul_div_cancel _ (by omega : 0 < 500*l),
    Nat.mul_div_cancel _ (by omega : 0 < 500*l),B.size_chart]

theorem level_mono (hm : n ≤ m) : level B l Q n ≤ level B l Q m :=
  Submodule.map_mono (B.view_mono
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm))
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)))

theorem H_mono (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) : Monotone (H B l Q) :=
  fun _ _ h => Submodule.finrank_mono (level_mono h)

theorem level_mul (hl : 0 < l) (hx : x ∈ level B l Q i) (hy : y ∈ level B l Q j) :
    x*y ∈ level B l Q (i+j) := by
  obtain ⟨p,hp,rfl⟩ := level_iff.mp hx
  obtain ⟨q,hq,rfl⟩ := level_iff.mp hy
  have hb (b : ℕ) : b*i/(500*l) + b*j/(500*l) ≤ b*(i+j)/(500*l) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 500*l),add_mul,mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
  exact level_iff.mpr ⟨_,B.frame_mono (hb _) (hb _) (B.frame_mul hp hq),
    by simp only [up,map_mul]⟩

theorem level_one (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (n : ℕ) :
    (1 : Ext E ⧸ Q) ∈ level B l Q n :=
  level_iff.mpr ⟨_,B.one_frame E _ _,by simp [up]⟩

theorem level_pow (hl : 0 < l) (hx : x ∈ level B l Q i) (n : ℕ) :
    x^n ∈ level B l Q (n*i) := by
  induction n with
  | zero => rw [pow_zero];exact level_one ..
  | succ n ih => rw [pow_succ,Nat.succ_mul];exact level_mul hl ih hx

theorem level_of_cap (hs : Speeds B l s v) (ho : WeightCap (fun _ => 1) a F)
    (ht : WeightCap Fin.val w F) (ha : 500*a ≤ n*s) (hw : 500*w ≤ n*v) :
    up Q F ∈ level B l Q n := by
  have hl : 0 < 500*l := by have := hs.pos;omega
  refine level_iff.mpr ⟨F,B.mem_frame.mpr ⟨?_,?_⟩,rfl⟩
  · rw [hs.first]
    apply ho.mono
    rw [Nat.le_div_iff_mul_le hl]
    calc
      _ = l*(500*a) := by ring
      _ ≤ l*(n*s) := Nat.mul_le_mul_left _ ha
      _ = l*s*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs.horizontal
  · rw [hs.second]
    apply ht.mono
    rw [Nat.le_div_iff_mul_le hl]
    calc
      _ = l*(500*w) := by ring
      _ ≤ l*(n*v) := Nat.mul_le_mul_left _ hw
      _ = l*v*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs.vertical

/-- D and A can use the wider allowance 280. S always fits in 253. -/
structure Room (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (D A S : Poly E) : Prop where
  pos : 0 < l
  nonzero : up Q D ≠ 0
  graph : pole Q * up Q D = up Q A
  den : up Q D ∈ level B l Q 280
  num : up Q A ∈ level B l Q 280
  lastSlot : up Q S ∈ level B l Q 253

theorem room (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=50 ∨ v=76 ∨ 95 ≤ v)
    (hz : Data R (s/2) ((v+1)/2)) (hd : sep R ∉ base Q) (he : eqn (sep R) (num d R) ∈ Q) :
    Room B l Q (sep R) (num d R) (last R) := by
  refine ⟨hs.pos,fun h => hd (show inc E (sep R) ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp h),?_,?_,?_,?_⟩
  · rw [mul_comm]
    exact (show up Q (sep R) * pole Q = up Q (num d R) by
      unfold up pole
      rw [←map_mul]
      exact Ideal.Quotient.eq.mpr he)
  · exact level_of_cap hs hz.sep_bounds.1 hz.sep_bounds.2 (by omega) (by omega)
  · exact level_of_cap hs (hz.num_bounds d).1 (hz.num_bounds d).2 (by omega) (by omega)
  · exact level_of_cap hs hz.last_bounds.1 hz.last_bounds.2 (by omega) (by omega)

/-- Exponent of S that is present after combining W and V powers. -/
def need (m k : ℕ) := 2*k-m
def width (m k : ℕ) := 253*(m-need m k)
def factor (Q : Ideal (Ext E)) (S : Poly E) (m k : ℕ) := pole Q ^ k * up Q S ^ need m k
def layer (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m z k : ℕ) :=
  times (factor Q S m k) (level B l Q (width m k + z))

def rows (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m z : ℕ) :
    ℕ → Submodule E (Ext E ⧸ Q)
  | 0 => layer B l Q S m z 0
  | k+1 => rows B l Q S m z k ⊔ layer B l Q S m z (k+1)

instance layer_finite : FiniteDimensional E (layer B l Q S m z k) := by unfold layer;infer_instance
instance rows_finite : FiniteDimensional E (rows B l Q S m z k) := by
  induction k with
  | zero => rw [rows];infer_instance
  | succ k ih => rw [rows];infer_instance

theorem inside_rows (h : i ≤ k) : layer B l Q S m z i ≤ rows B l Q S m z k := by
  induction k with
  | zero => rw [show i=0 by omega,rows]
  | succ k ih =>
    rw [rows]
    rcases eq_or_lt_of_le h with he|he
    · rw [he];exact le_sup_right
    exact (ih (by omega)).trans le_sup_left

/-- Products of chart slots, before collecting equal powers of W. -/
inductive Cover (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m : ℕ) :
    (Ext E ⧸ Q) → Prop
  | single (r j : ℕ) (x : Ext E ⧸ Q) (hr : 2*r+j ≤ m)
      (hx : x ∈ level B l Q (253*(m-j))) :
      Cover B l Q S m (pole Q ^ r * (up Q S * pole Q)^j * x)
  | add {x y : Ext E ⧸ Q} (hx : Cover B l Q S m x) (hy : Cover B l Q S m y) :
      Cover B l Q S m (x+y)

namespace Cover
theorem mul_single (hl : 0 < l) (hx : Cover B l Q S m x) (hr : 2*r+j ≤ n)
    (hy : y ∈ level B l Q (253*(n-j))) :
    Cover B l Q S (m+n) (x * (pole Q ^ r * (up Q S*pole Q)^j * y)) := by
  induction hx with
  | single p q u hp hu =>
    have hz := single (S:=S) (m:=m+n) (p+r) (q+j) (u*y)
      (by omega) (level_mono (by omega) (level_mul hl hu hy))
    rw [pow_add,pow_add] at hz
    convert hz using 1
    ring
  | add _ _ ih iq => rw [add_mul];exact ih.add iq

theorem mul (hl : 0 < l) (hx : Cover B l Q S m x) (hy : Cover B l Q S n y) :
    Cover B l Q S (m+n) (x*y) := by
  induction hy with
  | single r j u hr hu => exact mul_single hl hx hr hu
  | add _ _ ih iq => rw [mul_add];exact ih.add iq

theorem collect (hl : 0 < l) (hS : up Q S ∈ level B l Q 253) (hx : Cover B l Q S m x) (z : ℕ) :
    x ∈ rows B l Q S m z m := by
  induction hx with
  | single r j u hr hu =>
    let k := r+j
    have hk : k ≤ m := by unfold k;omega
    have hj : need m k ≤ j := by unfold need k;omega
    let p := j-need m k
    have hj' : need m k+p=j := by unfold p;omega
    have hv := level_mul hl (level_pow hl (show up Q S ∈ level B l Q 253 from by
      exact hS) p) hu
    have hw : p*253+253*(m-j) ≤ width m k+z := by unfold width;omega
    apply inside_rows hk
    refine ⟨_,level_mono hw hv,?_⟩
    change factor Q S m k * _ = _
    rw [factor,show k = r+j from rfl,pow_add,mul_pow]
    have he : up Q S ^ need m k * up Q S ^ p = up Q S ^ j := by rw [←pow_add,hj']
    rw [←he]
    ring
  | add _ _ ih iq => exact Submodule.add_mem _ ih iq

theorem slot (hl : 0 < l) (i : Slots B l) :
    Cover B l Q (last R) (500*l) (Ideal.Quotient.mk Q ((chart B hl R).tile (MvPolynomial.X i))) := by
  have he : (chart B hl R).tile (MvPolynomial.X i) = tile B l R i := aeval_X ..
  rw [he]
  cases i with
  | inr j =>
    have h := single (S:=last R) (m:=500*l) 0 j.val 1 (by omega)
      (level_one B l Q (253*(500*l-j.val)))
    simpa [tile,V,up,pole] using h
  | inl z =>
    obtain ⟨p,i⟩ := z
    have hm : monomial p.val 1 ∈ B.frame E (B.a*253) (B.b*253) := by
      rw [Box.frame,mem_restrictSupport_iff]
      rw [support_monomial,ite_eq_right one_ne_zero,Finset.coe_singleton,Set.singleton_subset_iff]
      exact p.property
    have hz : up Q (monomial p.val 1) ∈ level B l Q (253*(500*l-0)) := by
      apply level_iff.mpr
      rw [Nat.sub_zero,←mul_assoc B.a 253,←mul_assoc B.b 253,Nat.mul_div_cancel _ (by omega : 0 < 500*l),
        Nat.mul_div_cancel _ (by omega : 0 < 500*l)]
      exact ⟨_,hm,rfl⟩
    have h := single (S:=last R) (m:=500*l) i.val 0 _ (by omega) hz
    simpa [tile,up,pole,mul_comm] using h

theorem polynomial (hl : 0 < l) {p : MvPolynomial (Slots B l) E} (hp : p.totalDegree ≤ n) :
    Cover B l Q (last R) (n*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile p)) := by
  refine degree_induct (fun k f =>
    Cover B l Q (last R) (k*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile f))) ?_ ?_ ?_ hp
  · intro k c
    have hh : up Q (C c) ∈ level B l Q (253*(k*(500*l)-0)) := by
      exact level_iff.mpr ⟨_,B.mem_frame.mpr ⟨(WeightCap.const c).mono (Nat.zero_le _),
        (WeightCap.const c).mono (Nat.zero_le _)⟩,rfl⟩
    have h := single (S:=last R) (m:=k*(500*l)) 0 0 _ (by omega) hh
    rw [show (chart B hl R).tile (C c) = C c from (chart B hl R).tile.commutes c]
    simpa [up,inc] using h
  · intro k p q hp hq
    rw [map_add,map_add]
    exact hp.add hq
  · intro k p i hp
    rw [map_mul,map_mul,Nat.succ_mul]
    exact mul hl hp (slot hl i)

end Cover

def graph_view (hl : 0 < l) (R : Driver E) (Q : Ideal (Ext E)) (n : ℕ) :=
  (quotientDegreeLE ((chart B hl R).pull Q) n).map ((chart B hl R).factor Q).toLinearMap

instance graph_finite {hl : 0 < l} :
    FiniteDimensional E (graph_view (B:=B) hl R Q n) := by unfold graph_view;infer_instance

def graphH (B : Box J) (hl : 0 < l) (R : Driver E) (Q : Ideal (Ext E)) (n : ℕ) :=
  affineHilbertFunction ((chart B hl R).pull Q) n

theorem graphH_rank (hl : 0 < l) (R : Driver E) (Q : Ideal (Ext E)) (n : ℕ) :
    graphH B hl R Q n = finrank E (graph_view (B:=B) hl R Q n) :=
  (Submodule.equivMapOfInjective ((chart B hl R).factor Q).toLinearMap
    ((chart B hl R).factor_bij Q).1 _).finrank_eq

theorem graphH_lower (hl : 0 < l) (B : Box J) (R : Driver E) (Q : Ideal (Ext E)) (n : ℕ) :
    affineHilbertFunction ((B.chart E).pull (base Q)) (253*n) ≤ graphH B hl R Q n := by
  rw [← B.size_chart,graphH_rank]
  have hle : (B.view (base Q) (B.a*(253*n)) (B.b*(253*n))).map
      (inclusion Q).toLinearMap ≤ graph_view (B:=B) hl R Q n := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,hp,rfl⟩ := B.mem_view.mp hx
    obtain ⟨hp₁,hp₂⟩ := B.mem_frame.mp hp
    obtain ⟨g,hg,he⟩ := chart_base B (R:=R) hl hp₁ hp₂ (r:=0) (by omega)
    rw [pow_zero,mul_one] at he
    refine ⟨_,mk_mem_quotientDegreeLE hg,?_⟩
    change Ideal.Quotient.mk Q ((chart B hl R).tile g) = Ideal.Quotient.mk Q (inc E p)
    rw [he]
  exact (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.trans_le
    (Submodule.finrank_mono hle)

end Pine71.Pole
end


/-! A common shift of all layers makes the lost ranks telescope before
we round to the original chart. This removes the need to control any
quasipolynomial of the fractional degree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical

section Estimates
open Polynomial
variable {P : Polynomial ℚ}

theorem eval_quad (h : P.natDegree ≤ 2) (x : ℚ) :
    P.eval x = P.coeff 2*x^2 + P.coeff 1*x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 3 by omega)]
  simp [sum_range_succ]
  ring

theorem eval_line (h : P.natDegree ≤ 1) (x : ℚ) :
    P.eval x = P.coeff 1*x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 2 by omega)]
  simp [sum_range_succ]
  ring

theorem coeff_quad_le (h : P.natDegree ≤ 2) {a b c : ℚ}
    (he : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) ≤ a*(n:ℚ)^2+b*n+c) :
    P.coeff 2 ≤ a := by
  let M := Polynomial.monomial 2 a + Polynomial.monomial 1 b + Polynomial.C c
  have hm : M.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_add_le ..).trans
      (max_le (Polynomial.natDegree_monomial_le _) ((Polynomial.natDegree_monomial_le _).trans (by decide)))
  have hh : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) ≤ M.eval (n:ℚ) := by
    simpa only [M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
  have ht := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le h hm hh
  simpa [M,Polynomial.coeff_monomial] using ht

theorem coeff_line_ge (h : P.natDegree ≤ 1) {a b : ℚ}
    (he : ∀ᶠ n : ℕ in atTop, a*(n:ℚ)+b ≤ P.eval (n:ℚ)) :
    a ≤ P.coeff 1 := by
  let M := Polynomial.monomial 1 a + Polynomial.C b
  have hm : M.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_monomial_le _) (by simp))
  have hh : ∀ᶠ n : ℕ in atTop, M.eval (n:ℚ) ≤ P.eval (n:ℚ) := by
    simpa only [M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
  have ht := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm h hh
  simpa [M,Polynomial.coeff_monomial] using ht

theorem ramp_sum (n : ℕ) :
    (∑ i ∈ range n, ((n:ℚ) - i - 1)) = n*(n-1:ℚ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have hh : ∑ i ∈ range n, ((n:ℚ)+1-i-1) =
        ∑ i ∈ range n, (((n:ℚ)-i-1)+1) := by
      exact sum_congr rfl fun i _ => by ring
    rw [hh,sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul]
    ring

theorem area (n : ℕ) :
    (∑ i ∈ range (n+n), (width (n+n) (i+1) : ℚ)) ≤ 253*3*((n+n:ℕ):ℚ)^2/4 := by
  rw [sum_range_add]
  have hf : (∑ i ∈ range n, (width (n+n) (i+1) : ℚ)) = n*(253*(n+n:ℚ)) := by
    have hh (i : ℕ) (hi : i ∈ range n) : width (n+n) (i+1) = 253*(n+n) := by
      have := mem_range.mp hi
      unfold width need
      omega
    rw [sum_congr rfl (fun i hi => Nat.cast_inj (R:=ℚ) |>.mpr (hh i hi)),sum_const,card_range,nsmul_eq_mul]
    push_cast
    rfl
  have ht : (∑ i ∈ range n, (width (n+n) (n+i+1) : ℚ)) =
      506*(∑ i ∈ range n, ((n:ℚ)-i-1)) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have he := mem_range.mp hi
    have hh : width (n+n) (n+i+1) = 506*(n-(i+1)) := by unfold width need;omega
    rw [hh,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hf,ht,ramp_sum]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℚ) n]

/-- Bound the error of one long difference. Only finitely many initial
values can be off the Hilbert polynomial. -/
theorem difference (K : ℕ) {f : ℕ → ℕ} (hm : Monotone f) (hp : P.natDegree ≤ 2)
    (he : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) = (f n:ℚ)) :
    ∃ d : ℚ, ∀ n : ℕ, (f (n+K):ℚ) ≤ (f n:ℚ) + 2*P.coeff 2*(K:ℚ)*n + d := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  let D := fun n : ℕ => (f (n+K):ℚ) - f n - 2*P.coeff 2*(K:ℚ)*n
  let u := P.coeff 2 * (K:ℚ)^2 + P.coeff 1 * (K:ℚ)
  refine ⟨max u (∑ i ∈ range k, |D i|),fun n => ?_⟩
  by_cases h : n < k
  · have hh : |D n| ≤ ∑ i ∈ range k, |D i| :=
      single_le_sum (f:=fun i => |D i|) (fun _ _ => abs_nonneg _) (mem_range.mpr h)
    have hx := (le_abs_self (D n)).trans (hh.trans (le_max_right u _))
    unfold D at hx ⊢
    linarith only [hx]
  have h₁ := hk n (by omega)
  have h₂ := hk (n+K) (by omega)
  rw [←h₁,←h₂,eval_quad hp,eval_quad hp]
  push_cast
  have hh := le_max_left u (∑ i ∈ range k, |D i|)
  unfold u at hh ⊢
  linarith only [hh]

end Estimates


end Pine71.Pole
end
end UnitQuinticLocal

section UnitQuinticRoom
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {R : Driver E} {D A S F : Poly E} {Q : Ideal (Ext E)} {x y : Ext E ⧸ Q}
  {s v a w l m n i j k z r t c q : ℕ} {B : Box J}


/-- The extra equation only has to bound the cost of decreasing the
power of the pole. A coefficient can vanish on the entire surface. -/
def Relation (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (c : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ 8 ∧ ∃ x ∈ level B l Q c, x ≠ 0 ∧
    ∃ f : ℕ → (Ext E ⧸ Q), (∀ i < q, f i ∈ level B l Q c) ∧
      pole Q ^ q * x = ∑ i ∈ range q, pole Q ^ i * f i

theorem simple_relation (hx : x ∈ level B l Q c) (hy : y ∈ level B l Q c)
    (hx' : x ≠ 0) (he : pole Q * x = y) : Relation B l Q c := by
  refine ⟨1,by decide,by decide,x,hx,hx',fun _ => y,fun _ _ => hy,?_⟩
  simp [he]

theorem Room.basic (h : Room B l Q D A S) : Relation B l Q 280 :=
  simple_relation h.den h.num h.nonzero h.graph

theorem Room.step (h : Room B l Q D A S) (hk : k+1 ≤ m) (hi : i ≤ k)
    (hx : x ∈ level B l Q (width m (k+1)+z)) (hy : y ∈ level B l Q c) :
    pole Q ^ i * y * (up Q S ^ need m (k+1) * x) ∈ rows B l Q S m (c+z) k := by
  let j := need m (k+1)-need m i
  have hsum : need m i+j = need m (k+1) := by unfold j need;omega
  have hn : j*253+(c+(width m (k+1)+z)) ≤ width m i + (c+z) := by
    unfold width j need
    omega
  have hm := level_mul h.pos (level_pow h.pos h.lastSlot j) (level_mul h.pos hy hx)
  apply inside_rows hi
  refine ⟨_,level_mono hn hm,?_⟩
  change factor Q S m i * _ = _
  rw [factor,←hsum,pow_add]
  ring

theorem Room.reduction (h : Room B l Q D A S) (hk : k+1 ≤ m) (h₀ : 8 ≤ k+1)
    (hx : x ∈ level B l Q (width m (k+1)+z)) (hq : 0 < q) (hq' : q ≤ 8)
    {f : ℕ → Ext E ⧸ Q} (hf : ∀ i < q, f i ∈ level B l Q c)
    (he : pole Q ^ q * y = ∑ i ∈ range q, pole Q ^ i * f i) :
    factor Q S m (k+1) * (y*x) ∈ rows B l Q S m (c+z) k := by
  have hr : factor Q S m (k+1) * (y*x) =
      pole Q ^ (k+1-q) * (pole Q ^ q*y) * (up Q S ^ need m (k+1)*x) := by
    rw [←mul_assoc (pole Q ^ (k+1-q)),←pow_add,Nat.sub_add_cancel (by omega : q ≤ k+1),factor]
    ring
  rw [hr,he,mul_sum,sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [←mul_assoc (pole Q ^ (k+1-q)),←pow_add]
  rw [mem_range] at hi
  exact h.step hk (by omega) hx (hf i hi)

theorem Room.clear (h : Room B l Q D A S) (hk : k ≤ 7) (hm : k ≤ m)
    (hx : x ∈ rows B l Q S m z k) :
    up Q D ^ 8 * x ∈ level B l Q (253*m+2240+z) := by
  have clear (i : ℕ) (hi : i ≤ 8) (hi' : i ≤ m) (y) (hy : y ∈ layer B l Q S m z i) :
      up Q D ^ 8 * y ∈ level B l Q (253*m+2240+z) := by
    obtain ⟨v,hv,rfl⟩ := hy
    change up Q D ^ 8 * (factor Q S m i*v) ∈ _
    have ht := level_mul h.pos (level_pow h.pos h.den (8-i)) <|
      level_mul h.pos (level_pow h.pos h.num i) <|
        level_mul h.pos (level_pow h.pos h.lastSlot (need m i)) hv
    have hu : up Q D ^ 8 * (factor Q S m i*v) =
        up Q D ^ (8-i)*(up Q A ^ i*(up Q S ^ (need m i)*v)) := by
      conv_lhs => lhs;rw [show 8=8-i+i by omega,pow_add]
      rw [←h.graph,mul_pow,factor]
      ring
    rw [hu]
    exact level_mono (by unfold width need;omega) ht
  induction k generalizing x with
  | zero =>
    rw [rows] at hx
    exact clear 0 (by decide) hm x hx
  | succ k ih =>
    rw [rows] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_add]
    exact Submodule.add_mem _ (ih (by omega) (by omega) hu) (clear _ (by omega) hm _ hv)

theorem Room.bound [Q.IsPrime] (h : Room B l Q D A S) (hr : Relation B l Q c)
    (hk : k ≤ m) (z : ℕ) :
    finrank E (rows B l Q S m (c+z) k) +
        ∑ i ∈ range k, H B l Q (width m (i+1)+z) ≤
      H B l Q (253*m+2240+(c+z)) + ∑ i ∈ range k, H B l Q (width m (i+1)+(c+z)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h₀ : k ≤ 7
    · have hle : times (up Q D ^ 8) (rows B l Q S m (c+z) k) ≤
          level B l Q (253*m+2240+(c+z)) := by
        rintro _ ⟨x,hx,rfl⟩
        exact h.clear h₀ hk hx
      have hh := Submodule.finrank_mono hle
      rw [times_rank (pow_ne_zero 8 h.nonzero)] at hh
      exact Nat.add_le_add hh (sum_le_sum fun i _ => H_mono B l Q (by omega))
    obtain _|k := k
    · omega
    obtain ⟨q,hq,hq',x,hx,hx',f,hf,he⟩ := hr
    have step := residual_rank (M:=rows B l Q S m (c+z) k)
      (V:=level B l Q (width m (k+1)+(c+z)))
      (P:=level B l Q (width m (k+1)+z)) hx'
      (fun _ hy => level_mono (by omega) (level_mul h.pos hx hy))
      (fun _ hy => h.reduction hk (by omega) hy hq hq' hf he)
    have hb := ih k (by omega) (by omega)
    rw [rows,sum_range_succ,sum_range_succ]
    simp only [layer,H] at *
    omega

theorem Room.raw [Q.IsPrime] (h : Room B l Q D A (last R)) (hr : Relation B l Q c) (n z : ℕ) :
    graphH B h.pos R Q n + ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+c*z) ≤
      H B l Q (253*(n*(500*l))+2240+c*(z+1)) +
      ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+c*(z+1)) := by
  have hle : graph_view (B:=B) h.pos R Q n ≤
      rows B l Q (last R) (n*(500*l)) (c+c*z) (n*(500*l)) := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hu
    exact Cover.collect h.pos h.lastSlot (Cover.polynomial h.pos hp) _
  rw [graphH_rank,show c*(z+1)=c+c*z by ring]
  exact (Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans (h.bound hr le_rfl _)

theorem Room.telescope [Q.IsPrime] (h : Room B l Q D A (last R))
    (hr : Relation B l Q c) (n z : ℕ) :
    z*graphH B h.pos R Q n + ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)) ≤
      z*H B l Q (253*(n*(500*l))+2240+c*z) +
      ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+c*z) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hm := Nat.mul_le_mul_left z (H_mono B l Q
      (show 253*(n*(500*l))+2240+c*z ≤ 253*(n*(500*l))+2240+c*(z+1) by rw [Nat.mul_succ];omega))
    have hs := h.raw hr n z
    rw [Nat.succ_mul z,Nat.succ_mul z]
    omega

end Pine71.Pole
end
end UnitQuinticRoom

section UnitQuinticVolume
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {R : Driver E} {D A S F : Poly E} {Q : Ideal (Ext E)} {x y : Ext E ⧸ Q}
  {s v a w l m n i j k z r t c q : ℕ} {B : Box J}

theorem H_diff (r : ℕ) (hl : 0 < l) (hd : dim (base Q) = 2) (B : Box J) :
    ∃ d : ℚ, ∀ t : ℕ, (H B l Q (t+r*(100*(500*l))):ℚ) ≤
      H B l Q t + (2 * coeff (B.chart E) (base Q) 2 * (100*(r:ℚ)+1) / (500*l:ℚ))*t + d := by
  let P := (B.chart E).pull (base Q)
  have hm : Monotone (affineHilbertFunction P) := by
    intro i j h
    unfold P
    rw [←H_chart hl,←H_chart hl]
    exact H_mono B l Q (Nat.mul_le_mul_right _ h)
  have hp : dim P = 2 := ((B.chart E).dimension (base Q)).trans hd
  obtain ⟨d,h⟩ := difference (100*r+1) hm hp.le (eventually_eval_affineHilbertPolynomial P)
  refine ⟨d,fun t => ?_⟩
  let n := t/(500*l)
  have h₁ : n*(500*l) ≤ t := Nat.div_mul_le_self ..
  have h₂ : t < (n+1)*(500*l) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (by omega)
  have hu := H_mono B l Q
    (show t+r*(100*(500*l)) ≤ (n+(100*r+1))*(500*l) by
      calc
        _ ≤ (n+1)*(500*l)+r*(100*(500*l)) := Nat.add_le_add_right h₂.le _
        _ = _ := by ring)
  have hv := H_mono B l Q h₁
  rw [H_chart hl] at hu hv
  let c := coeff (B.chart E) (base Q) 2
  have hc : 0 ≤ c := coeff_nonneg hd.le
  have ht : (n:ℚ) ≤ t/(500*l:ℚ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h₁
  have hz := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*c*(100*(r:ℚ)+1) by positivity)
  rw [←mul_div_assoc,mul_comm (2*c*(100*(r:ℚ)+1)) (t:ℚ),mul_div_assoc,mul_comm (t:ℚ)] at hz
  have h' := h n
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h'
  exact (Nat.cast_le.mpr hu).trans (h'.trans
    (add_le_add (add_le_add (Nat.cast_le.mpr hv) hz) le_rfl))

theorem fraction_bound (r : ℕ) {N m n : ℕ} (hN : 0 < N) (hm : m = n*N)
    (h2 : ∃ z, m=z+z) {c d b u f : ℚ} (hc : 0 ≤ c)
    (hs : (100*N:ℚ)*f ≤
      (100*N:ℚ)*(c*(253*n+(100*(r:ℚ)+5):ℚ)^2+b*(253*n+(100*(r:ℚ)+5):ℚ)+u) +
      (2*c*(100*(r:ℚ)+1)/N)*(∑ i ∈ range m,(width m (i+1):ℚ)) + m*d) :
    f ≤ ((64013+380*(r:ℚ))*c)*(n:ℚ)^2 +
        (2*c*253*(100*(r:ℚ)+5) + b*253+d/100)*(n:ℚ) +
        (c*(100*(r:ℚ)+5)^2 + b*(100*(r:ℚ)+5)+u) := by
  have hw : (∑ i ∈ range m,(width m (i+1):ℚ)) ≤ 253*3*(m:ℚ)^2/4 := by
    obtain ⟨z,hz⟩ := h2
    rw [hz]
    exact area z
  have ht := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*c*(100*(r:ℚ)+1)/(N:ℚ) by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (100*N:ℚ))
  refine hs.trans ?_
  refine (add_le_add (add_le_add le_rfl ht) le_rfl).trans ?_
  rw [hm,Nat.cast_mul]
  have he : (2*c*(100*(r:ℚ)+1)/N)*(253*3*((n:ℚ)*N)^2/4) =
      2*c*(100*(r:ℚ)+1)*253*3*(n:ℚ)^2*N/4 := by
    field_simp
    <;> ring
  rw [he]
  linarith only [show 0 ≤ c*(n:ℚ)^2*N by positivity,show 0 ≤ c*r*(n:ℚ)^2*N by positivity]

theorem Room.estimate [Q.IsPrime] (h : Room B l Q D A (last R))
    (hrel : Relation B l Q r) (hd : dim (base Q) = 2) :
    ∃ a b : ℚ, ∀ᶠ n : ℕ in atTop, (graphH B h.pos R Q n : ℚ) ≤
      ((64013+380*(r:ℚ))*coeff (B.chart E) (base Q) 2)*(n:ℚ)^2+a*n+b := by
  let N := 500*l
  let T := 100*N
  let p := affineHilbertPolynomial ((B.chart E).pull (base Q))
  let c := coeff (B.chart E) (base Q) 2
  have hc : 0 ≤ c := coeff_nonneg hd.le
  have hp : p.natDegree ≤ 2 := ((B.chart E).dimension _).trans_le hd.le
  have hl := h.pos
  have hN : 0 < N := by unfold N;omega
  obtain ⟨d,hf⟩ := H_diff r h.pos hd B
  refine ⟨2*c*253*(100*(r:ℚ)+5)+p.coeff 1*253+d/100,
    c*(100*(r:ℚ)+5)^2+p.coeff 1*(100*(r:ℚ)+5)+p.coeff 0,?_⟩
  obtain ⟨r',hr⟩ := eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
    ((B.chart E).pull (base Q)))
  filter_upwards [eventually_ge_atTop r'] with n hn
  let m := n*N
  have hm : ∃ z,m=z+z := ⟨n*(250*l),by unfold m N;ring⟩
  refine fraction_bound r (N:=N) (m:=m) hN rfl hm hc ?_
  have ht := h.telescope hrel n T
  have hv : (H B l Q (253*m+2240+r*T):ℚ) ≤
      c*(253*n+(100*(r:ℚ)+5):ℚ)^2+p.coeff 1*(253*n+(100*(r:ℚ)+5):ℚ)+p.coeff 0 := by
    have hle : 253*m+2240+r*T ≤ (253*n+(100*r+5))*(500*l) := by
      rw [show (253*n+(100*r+5))*(500*l)=253*m+5*(500*l)+r*T by unfold m T N;ring]
      omega
    refine (Nat.cast_le.mpr (H_mono B l Q hle)).trans ?_
    rw [H_chart h.pos,←hr _ (show r' ≤ 253*n+(100*r+5) by omega),eval_quad hp]
    push_cast
    exact le_rfl
  have hsum : (∑ i ∈ range m,(H B l Q (width m (i+1)+r*T):ℚ)) ≤
      ∑ i ∈ range m, ((H B l Q (width m (i+1)):ℚ) +
        (2*c*(100*(r:ℚ)+1)/(N:ℚ))*(width m (i+1):ℚ)+d) := by
    refine sum_le_sum fun i hi => ?_
    have h' := hf (width m (i+1))
    simpa only [T,N,Nat.cast_mul,Nat.cast_ofNat] using h'
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
  have ht' : (T:ℚ)*graphH B h.pos R Q n + (∑ i ∈ range m, (H B l Q (width m (i+1)):ℚ)) ≤
      T*(H B l Q (253*m+2240+r*T):ℚ) +
      ∑ i ∈ range m, (H B l Q (width m (i+1)+r*T):ℚ) := by
    exact_mod_cast ht
  have hv' := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℚ) T)
  rw [show (100:ℚ)*N = T by unfold T;push_cast;rfl]
  linarith only [ht',hsum,hv']

theorem Room.upper [Q.IsPrime] (h : Room B l Q D A (last R))
    (hrel : Relation B l Q r) (hd : dim (base Q) = 2) (hq : dim Q = 2) :
    coeff (chart B h.pos R) Q 2 ≤ (64013+380*(r:ℚ)) * coeff (B.chart E) (base Q) 2 := by
  obtain ⟨a,b,he⟩ := h.estimate hrel hd
  let I := (chart B h.pos R).pull Q
  have hi : (affineHilbertPolynomial I).natDegree ≤ 2 :=
    ((chart B h.pos R).dimension Q).trans_le hq.le
  apply coeff_quad_le hi (b:=a) (c:=b)
  filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
  rw [hl]
  exact hn

theorem lower (hl : 0 < l) (B : Box J) (R : Driver E)
    (hd : dim (base Q) = 1) (hq : dim Q = 1) :
    251 * coeff (B.chart E) (base Q) 1 ≤ coeff (chart B hl R) Q 1 := by
  let I := (chart B hl R).pull Q
  let P := (B.chart E).pull (base Q)
  have hi : (affineHilbertPolynomial I).natDegree ≤ 1 :=
    ((chart B hl R).dimension Q).trans_le hq.le
  have hp : (affineHilbertPolynomial P).natDegree ≤ 1 :=
    ((B.chart E).dimension _).trans_le hd.le
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num : (251:ℚ) ≤ 253)
    (coeff_nonneg (B:=B.chart E) hd.le)) ?_
  apply coeff_line_ge hi (b:=(affineHilbertPolynomial P).coeff 0)
  obtain ⟨r,hr⟩ := eventually_atTop.1 (eventually_eval_affineHilbertPolynomial P)
  filter_upwards [eventually_ge_atTop r,eventually_eval_affineHilbertPolynomial I] with n hn he
  have ht := hr (253*n) (by omega)
  rw [eval_line hp] at ht
  push_cast at ht
  rw [he]
  have hu : (affineHilbertFunction P (253*n):ℚ) ≤ affineHilbertFunction I n :=
    Nat.cast_le.mpr (graphH_lower hl B R Q n)
  change 253*(affineHilbertPolynomial P).coeff 1*n+(affineHilbertPolynomial P).coeff 0 ≤ _
  linarith only [ht,hu]

end Pine71.Pole
end
end UnitQuinticVolume

section UnitSurfaceFootprint
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Trace.Footprint
open MvPolynomial Finset Koala73.Geometry Filter
open scoped Classical
local notation "J" => Fin 4
local notation "Indices" => (Fin 4 →₀ ℕ)
variable {E : Type} [Field E] {I : Ideal (MvPolynomial J E)}
  {S : Set Indices} {n c q m : ℕ} {u : Indices}
  {i j : J}


def sample (i j : J) (a : J → Fin c) (x y : ℕ) : Indices :=
  Finsupp.equivFunOnFinite.symm (fun b => if b=i then x else if b=j then y else (a b).val)

theorem at_slot (i j : J) (a : J → Fin c) (x y : ℕ) (b : J) :
    sample i j a x y b = if b=i then x else if b=j then y else (a b).val := rfl

def tags (S : Set Indices) (n c : ℕ) :=
  (univ : Finset (J × J × (J → Fin c))).filter fun p =>
    p.1 < p.2.1 ∧ (p.2.2 p.1).val=0 ∧ (p.2.2 p.2.1).val=0 ∧
      sample p.1 p.2.1 p.2.2 n n ∈ S

theorem tag {p : J × J × (J → Fin c)} :
    p ∈ tags S n c ↔ p.1 < p.2.1 ∧ (p.2.2 p.1).val=0 ∧ (p.2.2 p.2.1).val=0 ∧
      sample p.1 p.2.1 p.2.2 n n ∈ S := by simp only [tags,mem_filter,mem_univ,true_and]

def row (p : ↥(tags S n c)) (x y : ℕ) : Indices :=
  sample p.val.1 p.val.2.1 p.val.2.2 (c+x) (c+y)

theorem large (p : ↥(tags S n c)) (x y : ℕ) (b : J) :
    c ≤ row p x y b ↔ b=p.val.1 ∨ b=p.val.2.1 := by
  rw [row,at_slot]
  split_ifs <;> omega

theorem unique (p p' : ↥(tags S n c)) {x y x' y' : ℕ} (he : row p x y = row p' x' y') :
    p=p' ∧ x=x' ∧ y=y' := by
  have hh (b : J) : b=p.val.1 ∨ b=p.val.2.1 ↔ b=p'.val.1 ∨ b=p'.val.2.1 := by
    rw [←large p x y,←large p' x' y',he]
  obtain ⟨hl,ha,hb,_⟩ := tag.mp p.property
  obtain ⟨hl',ha',hb',_⟩ := tag.mp p'.property
  have h₀ := hh p.val.1
  have h₁ := hh p'.val.1
  have h₂ := hh p.val.2.1
  have h₃ := hh p'.val.2.1
  have ei : p.val.1 = p'.val.1 := by omega
  have ej : p.val.2.1 = p'.val.2.1 := by omega
  have ht (b) := DFunLike.congr_fun he b
  simp only [row,at_slot,ei,ej] at ht
  rw [ei] at ha
  rw [ej] at hb
  refine ⟨Subtype.ext (Prod.ext ei (Prod.ext ej ?_)),?_,?_⟩
  · funext b
    specialize ht b
    apply Fin.ext
    by_cases h : b=p'.val.1
    · exact h.symm ▸ (ha.trans ha'.symm)
    by_cases h' : b=p'.val.2.1
    · exact h'.symm ▸ (hb.trans hb'.symm)
    simpa [h,h'] using ht
  · simpa using ht p'.val.1
  · simpa [ne_of_gt hl'] using ht p'.val.2.1

theorem degree_bound (p : ↥(tags S n c)) (x y : ℕ) :
    (row p x y).degree ≤ 4*c+x+y := by
  rw [Finsupp.degree_eq_sum]
  calc
    _ ≤ ∑ b : J, ((if b=p.val.1 then x else 0)+(if b=p.val.2.1 then y else 0)+c) := by
      refine sum_le_sum fun b _ => ?_
      rw [row,at_slot]
      split_ifs <;> omega
    _ = _ := by simp [sum_add_distrib];ring

theorem many (hs : IsLowerSet S) (hn : 4*c+2*q ≤ n) :
    (tags S n c).card*(q+1)^2 ≤ {e : Indices | e ∈ S ∧ e.degree ≤ n}.ncard := by
  let f : (↥(tags S n c) × Fin (q+1) × Fin (q+1)) → Indices := fun v =>
    row v.1 v.2.1.val v.2.2.val
  have hf : Function.Injective f := by
    rintro ⟨p,x,y⟩ ⟨p',x',y'⟩ h
    obtain ⟨hp,hx,hy⟩ := unique p p' (x:=x.val) (x':=x'.val) (y:=y.val) (y':=y'.val) h
    exact Prod.ext hp (Prod.ext (Fin.ext hx) (Fin.ext hy))
  have hsub : Set.range f ⊆ {e : Indices | e ∈ S ∧ e.degree ≤ n} := by
    rintro _ ⟨⟨p,x,y⟩,rfl⟩
    refine ⟨hs ?_ (tag.mp p.property).2.2.2,(degree_bound p x.val y.val).trans (by omega)⟩
    intro b
    change row p x.val y.val b ≤ _
    rw [row,at_slot,at_slot]
    split_ifs <;> omega
  have hfin : {e : Indices | e ∈ S ∧ e.degree ≤ n}.Finite :=
    (Finsupp.finite_of_degree_le n).subset (fun _ h => h.2)
  have hc := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_range_of_injective hf] at hc
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    pow_two] using hc

theorem third_small (hs : IsLowerSet S) (hc : 0 < c) (hb : (tags S n c).card < c)
    (hu : u ∈ S) (hij : i < j) (hi : n ≤ u i) (hj : n ≤ u j)
    (k : J) (hk : k ≠ i) (hk' : k ≠ j) : u k < c := by
  by_contra! h
  let a := fun x : Fin c => fun b : J => if b=k then x else ⟨0,hc⟩
  have hmem (x : Fin c) : (i,j,a x) ∈ tags S n c := by
    refine tag.mpr ⟨hij,by simp [a,Ne.symm hk],by simp [a,Ne.symm hk'],hs ?_ hu⟩
    intro b
    change sample i j (a x) n n b ≤ _
    rw [at_slot]
    by_cases hx : b=k
    · subst b;simp [hk,hk',a];omega
    simp only [a,if_neg hx]
    split_ifs <;> first | exact Nat.zero_le _ | subst b;assumption
  let f : Fin c → ↥(tags S n c) := fun x => ⟨_,hmem x⟩
  have hinj : Function.Injective f := by
    intro x y he
    simpa [f,a] using congrArg (fun z : ↥(tags S n c) => z.val.2.2 k) he
  have hh := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin,Fintype.card_coe] at hh
  omega

end Pine71.Trace.Footprint
end
end UnitSurfaceFootprint
