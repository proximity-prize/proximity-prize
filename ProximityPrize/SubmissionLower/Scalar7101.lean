import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.ScalarSection
import ProximityPrize.SubmissionLower.ScalarPairRate
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.Upper7101
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Valuation.LocalSubring
set_option linter.all false

set_option Elab.async false

section ScalarAuxiliary
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Graph
variable {G : Graph E} {k : ℕ}

def shiftTerm (G : Graph E) (a : Coord →₀ ℕ) (c : E) (k : ℕ) :=
  monomial (a.erase 3) c * (-G.Q)^(a 3) * G.A^(k-a 3)

theorem shiftTerm_mask (G : Graph E) (a : Coord →₀ ℕ) (c : E) (k : ℕ) :
    WeightCap (mask 2) 0 (G.shiftTerm a c k) := by
  have hv : WeightCap (mask 2) 0 (monomial (a.erase 3) c : MvPolynomial Coord E) := by
    apply kept_iff.mpr
    intro i hi
    by_cases he : c = 0
    · simp [he] at hi
    rw [vars_monomial he] at hi
    have hi' := hi
    by_contra he
    have hi'' : i=3 := by omega
    rw [hi'',Finsupp.support_erase] at hi'
    exact notMem_erase _ _ hi'
  exact ((hv.mul ((kept_iff.mpr G.fixed).neg.pow (a 3))).mul
    ((kept_iff.mpr G.lower).pow (k-a 3))).mono (by simp)

theorem Bounded.shift_weight {W : Coord → ℕ} {a : Coord →₀ ℕ} (h : G.Bounded 9 2)
    (c : E) {j e m : ℕ} (hA : WeightCap W j G.A) (hQ : WeightCap W (j+W 3) G.Q)
    (ha : Finsupp.weight W a ≤ e) (hm : a 3 ≤ k) (hc : e+k*j ≤ m) :
    WeightCap W m (G.shiftTerm a c k) := by
  have h₀ : WeightCap W (Finsupp.weight W (a.erase 3)) (monomial (a.erase 3) c : MvPolynomial Coord E) := by
    intro i hi
    rw [mem_singleton.mp (support_monomial_subset hi)]
  have he : a.erase 3 + Finsupp.single 3 (a 3) = a := by
    ext i;by_cases hi : i=3 <;> simp [hi]
  have hw := congrArg (Finsupp.weight W) he
  rw [map_add,Finsupp.weight_single,smul_eq_mul] at hw
  refine ((h₀.mul (hQ.neg.pow (a 3))).mul (hA.pow (k-a 3))).mono ?_
  rw [Nat.sub_mul,mul_add]
  have h₁ := Nat.mul_le_mul_right j hm
  omega

theorem shiftTerm_equiv (G : Graph E) (a : Coord →₀ ℕ) (c : E) (h : a 3 ≤ k) :
    Ideal.Quotient.mk (Ideal.span {G.law}) (G.shiftTerm a c k) =
      Ideal.Quotient.mk (Ideal.span {G.law}) ((monomial a c)*G.A^k) := by
  let π := Ideal.Quotient.mk (Ideal.span {G.law})
  have he : π (-G.Q) = π (MvPolynomial.X 3)*π G.A := by
    rw [←map_mul,mul_comm (MvPolynomial.X 3)]
    have hh : π G.law = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    change π (G.A * MvPolynomial.X 3 + G.Q) = 0 at hh
    rw [map_add] at hh
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hh).symm
  have ha : monomial a c = monomial (a.erase 3) c * MvPolynomial.X 3 ^ (a 3) := by
    rw [←monomial_add_single]
    apply congrArg (fun y : Coord →₀ ℕ => monomial y c)
    ext j
    by_cases hj : j = 3 <;> simp [hj]
  change π (G.shiftTerm a c k) = π (monomial a c * G.A^k)
  rw [shiftTerm,map_mul,map_mul,map_pow,he,map_pow,ha,map_mul,map_mul,map_pow,map_pow,
    mul_pow,←mul_assoc,mul_assoc _ (π G.A ^ _),←pow_add,Nat.add_sub_of_le h]

theorem Bounded.clear_section (h : G.Bounded 9 2)
    (ho : WeightCap (fun _ => 1) 170000 Q) (hi : WeightCap Fin.val 73500 Q) :
    ∃ F, active F 2 ∧ WeightCap (fun _ => 1) 441000 F ∧ WeightCap Fin.val 98000 F ∧
      F-Q*G.A^24500 ∈ Ideal.span {G.law} := by
  let F := ∑ a ∈ Q.support,G.shiftTerm a (Q.coeff a) 24500
  have hk (a) (ha : a ∈ Q.support) : a 3 ≤ 24500 := by
    have he : Fin.val = three 3 := by funext i;fin_cases i <;> rfl
    have hv := hi a ha
    rw [he,three_fee] at hv
    omega
  refine ⟨F,kept_iff.mp (WeightCap.sum fun a _ => G.shiftTerm_mask _ _ _),?_,?_,?_⟩
  · exact WeightCap.sum fun a ha => h.shift_weight _ (WeightCap.of_total h.degA)
      (WeightCap.of_total h.degQ) (ho _ ha) (hk _ ha) (by decide)
  · exact WeightCap.sum fun a ha => h.shift_weight _ h.indA h.indQ (hi _ ha) (hk _ ha) (by decide)
  apply Ideal.Quotient.eq.mp
  unfold F
  conv_rhs => rw [as_sum Q,sum_mul]
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i hi => G.shiftTerm_equiv _ _ (hk i hi)

theorem Component.no_lower {R : MvPolynomial Coord E} (h : G.Component R)
    (ha : G.a = 0) (hq : active Q 2) (hn : Q ≠ 0) : Q ∉ Ideal.span {R} := by
  have hf : R ∣ MvPolynomial.X 3 := by
    have hh := h.factor
    rw [Graph.eqn,ha,zero_mul,add_zero] at hh
    exact (h.prime.dvd_or_dvd hh).resolve_left fun h' => h.unit (Ideal.mem_span_singleton.mpr h')
  have hx := (h.prime.irreducible.associated_of_dvd (MvPolynomial.prime_X.irreducible) hf).symm.dvd
  intro he
  obtain ⟨Z₀,hZ⟩ := hx.trans (Ideal.mem_span_singleton.mp he)
  apply hn
  rw [← Projection.back hq,hZ]
  simp [Projection.sectionAt]

end Graph
end Aster71
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
section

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
  {M : Motion E Coord} {f : ListFamily} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : ListRate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Graph
open MvPolynomial

namespace ListBoard
variable (h : ListBoard k b ι d j₀ T n r G B₀ s v₀ R)
include h

theorem sharp {U : Finset K} (hu : U ⊆ T)
    (hD : Ideal.span {R} ≤ D) (hp : D.IsPrime) (hd : dim D = m+1)
    (hh : m=1 ∨ m=2) (ht : 1 < U.card)
    (hs : ∀ z ∈ U,j₀ z ∈ zeroLocus E D)
    (htan : Tangent ((G.motion d).differential d) D)
    (hch : (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∈ D)
    {a : ℚ} (hfee : 95000/2*(64000/2:ℚ)^m ≤ a)
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ D →
      G.eqn ∈ I → (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1) :
    Cap (load D U j₀ (fun _ => 1)) (m+1) (a*coeff (B₀.chart E) D (m+1)) := by
  have hG := hD (Ideal.mem_span_singleton.mpr h.prime.factor)
  have hJ := h.jet.sub hu (le_refl 2)
  have hr (z : K) (hz : z ∈ U) := h.regular z (hu hz)
  have hv : (G.motion d).differential d (G.motion d).D-
      (G.motion d).D*(G.motion d).R ∈ D := by
    rw [G.diff_denom,sub_right_comm,sub_self,zero_sub]
    exact D.neg_mem hG
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := hJ.assemble (M:=G.motion d) rfl hr h.rate h.length hp ht hs htan hv hch
  exact graph_load_list h.physical g hJ hr h.rate h.bounds h.index h.horiz h.vert h.left h.right
    hG h.short hs hcut hd hh hfee

theorem auxiliary [CharP E 2130706433]
    {Q : MvPolynomial Coord E} (hQ : Q ∉ Ideal.span {R})
    (hcost : Tariff B₀ s v₀ Q 49000) (hz : ∀ z ∈ T,eval (j₀ z) Q = 0) :
    Cap (load (Ideal.span {R}) T j₀ (fun _ => 1)) 3
      ((390000000000000/8) * coeff (B₀.chart E) (Ideal.span {R}) 3) := by
  have hp := Ideal.isPrime_span_singleton_of_prime h.prime.prime
  by_cases ht : T.card ≤ 1
  · exact load_unit h.dim_eq (le_trans (by exact_mod_cast ht) (by norm_num : (1:ℚ) ≤ 390000000000000/8))
  by_cases hf : (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∈ Ideal.span {R}
  · apply h.sharp (m:=2) (Subset.refl T) le_rfl hp h.dim_eq (Or.inr rfl)
      (by omega) h.sites (h.prime.fixed d) hf (by norm_num)
    intro I hi _ he _
    have hh : G.eqn ≠ 0 := by
      intro hh
      apply h.prime.unit
      rw [←G.pd_eqn,hh,map_zero];exact Ideal.zero_mem _
    exact prime_first hi hh he
  have hr : ((r.c:ℚ)+1)*r.graph ≤ 7800000000 := by
    have ha : ((r.c:ℚ)+1)*r.graph*r.graph ≤ 518600000000000 := by
      exact_mod_cast h.rate.charges.2.2.2.1
    have hb : (r.c:ℚ)+1 ≤ 114500 := by exact_mod_cast h.rate.bounds.2.2.2.2.1
    have h₀ := mul_nonneg (by positivity : (0:ℚ) ≤ r.c+1) (sq_nonneg ((r.graph:ℚ)-67500))
    linarith only [ha,hb,h₀]
  refine (h.surface hf).uniform (d:=3) (l:=1) (le_trans zero_le_one (one_le_price_list h.rate 1))
    (by decide) le_rfl hp h.dim_eq hQ (hcost.allowed (by decide : 0<2) h.left h.right)
    (fun z h' => Ideal.mem_sup_right (thick_one.mpr (by rw [aeval_eq_eval];exact hz z h'))) (by decide) ?_
  unfold singlePrice
  push_cast
  linarith only [hr]

end ListBoard
open Census

theorem auxiliary_count_list [CharP E 2130706433]
    (hp : PhysicalBase k d ι n)
    (hj : ListJetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hb : G.Bounded 9 2)
    (he : ∀ z ∈ T,eval (j₀ z) G.law = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) G.A ≠ 0)
    (hshort : ListShortEq k G.law)
    (hprime : Prime G.law)
    {V : MvPolynomial Coord E} (hV : V ∉ Ideal.span {G.law})
    (ho : WeightCap (fun _ => 1) 170000 V) (hi : WeightCap Fin.val 73500 V)
    (hz' : ∀ z ∈ T, eval (j₀ z) V = 0) :
    (T.card:ℚ) ≤ 18720000000000000 := by
  rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
  · rw [ht,card_empty,Nat.cast_zero]
    norm_num
  have hd : ∀ y ∈ T,eval (G.point (j₀ y)) G.A ≠ 0 := by
    intro y hy
    rw [G.keep G.lower];exact ha y hy
  obtain ⟨R,hR⟩ := component (G.eval_eqn (he _ hz)) (hd _ hz)
  let B₀ := graphBox 9 2 hb.pos hb.wide
  have hh : Doubled B₀ 9 2 := ⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
  have hc : ListBoard k b ι d (G.point ∘ j₀) T n r G B₀ 9 2 R :=
    ⟨hp,G.jet_list hj,hr,hb,by decide,by decide,rfl,rfl,le_rfl,le_rfl,
      fun y hy => G.regular (hj.aligned _ hy) (he _ hy) (ha _ hy),
      fun y hy => hR.sites (G.eval_eqn (he _ hy)) (hd _ hy),hR,hshort⟩
  have hx : G.a = 0 := by by_contra h';have := hb.high h';omega
  have hl := hh.first_cost hR hx
  obtain ⟨Q,hq,hdq,hiq,hqc⟩ := hb.clear_section ho hi
  have hne : Q ≠ 0 := by
    intro h'
    rw [h',zero_sub,Ideal.neg_mem_iff] at hqc
    have hd' := (hprime.dvd_or_dvd (Ideal.mem_span_singleton.mp hqc)).resolve_left
      (fun h => hV (Ideal.mem_span_singleton.mpr h))
    obtain ⟨D,hD⟩ := hprime.dvd_of_dvd_pow hd'
    apply ha z hz
    rw [hD,map_mul,he _ hz,zero_mul]
  have ht : Tariff B₀ 9 2 Q 49000 := by
    refine ⟨?_,?_⟩
    · exact hq.reweight hdq (fun i hi => by fin_cases i <;> first | rfl | contradiction)
    · exact hq.reweight hiq (fun i hi => by fin_cases i <;> first | rfl | contradiction)
  have hqz (z : K) (hz : z ∈ T) : eval ((G.point ∘ j₀) z) Q = 0 := by
    rw [Function.comp_apply,G.keep hq]
    obtain ⟨D,hD⟩ := Ideal.mem_span_singleton.mp hqc
    have he' := congrArg (eval (j₀ z)) hD
    simpa only [map_sub,map_mul,hz' _ hz,he _ hz,zero_mul,sub_zero] using he'
  have hbound := cap_points (d:=3) (by simp) hc.sites (hc.auxiliary (hR.no_lower hx hq hne) ht hqz)
  rw [show Nat.factorial 3=6 by decide,Nat.cast_ofNat] at hbound
  unfold firstCost at hl
  push_cast at hl
  linarith only [hl,hbound]

end Graph
end Aster71
end
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
open Aster71 (Box Family lifted ShortEq)
section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers
open Aster71.Census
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

namespace Full
theorem section_count (h : Full f y H 10 4 T) (g : Concrete k f y) (hF : ShortEq k H)
    (hV : F ∉ Ideal.span {H})
    (ho : WeightCap (fun _ => 1) 170000 F) (hi : WeightCap Fin.val 73500 F)
    (hz : ∀ z ∈ T, eval (y z) (pderiv 3 H) ≠ 0 → eval (y z) F = 0) :
    (T.card:ℚ) ≤ 18720000000000000 + discard 10 4 := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small

  let q : Aster71.ListFamily :=
    ⟨f.r, f.g, f.labels, f.many, f.mass, fun hz => (g.scalar_degree hz).trans (by decide), f.inj⟩
  obtain ⟨L⟩ := q.basis
  obtain ⟨r,hr⟩ := Aster71.ListRate.valid L.range
  have hp : Aster71.PhysicalBase k g.d g.ι 2130706433 :=
    ⟨g.properties.inclusion,g.properties.deriv,g.properties.char,by decide,le_rfl⟩
  have hj : Aster71.ListJetData q g.ι (ν Polynomial.X) g.d y T 3 2130706433 := by
    have j := g.jets_at h.inside
    exact ⟨j.constant,j.unit,j.char,j.fresh,j.inside,j.values,j.init,j.aligned⟩
  have law := (h.model hg.toRoom).law
  have hq : Aster71.Law H 3 10 (2+2) := ⟨law.ordinary,law.index,law.upper⟩
  have small : Aster71.ListShortEq k H := by
    obtain ⟨P,N,c,⟨hh,hm⟩,hl,he⟩ := hF
    refine ⟨P,N,c,⟨?_,hm⟩,hl,he⟩
    intro u hu
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 131076 ≤ 132080)) _).trans (hh u hu)
  obtain ⟨G,heq,hb⟩ := Aster71.graph_decomp (s:=9) (v:=2) hq (by decide) (by decide) (by decide) (by decide)
  let p := fun z => eval (y z) (pderiv 3 G.law) = 0
  have hh : ∀ z ∈ T.filter (fun z => ¬p z),eval (y z) G.law = 0 :=
    fun z hz => heq.symm ▸ h.vanishes z (mem_filter.mp hz).1
  have ha : ∀ z ∈ T.filter (fun z => ¬p z),eval (y z) G.A ≠ 0 := by
    intro z hz
    rw [←G.pd_law]
    exact (mem_filter.mp hz).2
  have hp' := h.prime
  rw [←heq] at hp' small hV
  have bound := Aster71.Graph.auxiliary_count_list hp (hj.sub (filter_subset _ _) le_rfl)
    hr hb hh ha small hp' hV ho hi (by
      intro z h'
      apply hz z (mem_filter.mp h').1
      rw [←heq]
      exact (mem_filter.mp h').2)
  have hd := h.singular g.toSetup
  rw [←heq] at hd
  rw [←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
  exact add_le_add bound hd

end Full
end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

theorem regular_graph (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (h₁₀ : H.totalDegree = 10) (h₄ : Raw.index H = 4)
    (ha : a ≤ 170000) (hw : w ≤ 73500)
    (hb : F ∈ box k a w w) (hn : ¬ H ∣ F)
    (hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) H = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 H) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0) :
    n < 18730000000000000 := by
  have hf : toE F ∈ flat.frame E a w := by
    rw [flat_mem,base_degree,base_index]
    exact full_box.mp hb
  have hfull := h.full
  rw [h₁₀,h₄] at hfull
  obtain ⟨table⟩ := g.table
  have hbound := hfull.section_count table (h.toAtom.short g.seed)
    (F:=toE F) (fun he => hn ((local_dvd h.prime h.degree_pos).mp (Ideal.mem_span_singleton.mp he)))
    (by rw [←flat_standard.first];exact (flat.mem_frame.mp hf).1.mono ha) (by rw [←flat_standard.second];exact (flat.mem_frame.mp hf).2.mono hw) (by
      intro z hz' ht
      obtain ⟨hl,he⟩ := mem_filter.mp hz'
      rw [pderiv_map] at ht
      exact read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht)))
  apply Nat.cast_lt (α:=ℚ) |>.mp
  exact (lt_of_lt_of_le (Nat.cast_lt.mpr h.large) hbound).trans_le (by
    norm_num [Layers.discard, Layers.slice, costM, originRate, vRate])

end Scalar7109.Contact
end
end
end ScalarAuxiliary

section ScalarWindows
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
open Aster71

section

noncomputable section
namespace Scalar7109.Window
open Scalar7109.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def OnLine (p q a b c : ℕ) := (p+q)*b=p*a+q*c
def BelowLine (p q a b c : ℕ) := (p+q)*b≤p*a+q*c

theorem weights (hl : a≤b) (hh : b≤c) : ∃ p q,0<p+q ∧ OnLine p q a b c := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  by_cases hz : 0<t+s
  · exact ⟨t,s,hz,by unfold OnLine;ring⟩
  exact ⟨1,0,by decide,by unfold OnLine;simp;omega⟩

theorem OnLine.below (h : OnLine p q a b c) : BelowLine p q a b c := h.le

theorem OnLine.fixed (p q u : ℕ) : OnLine p q u u u := Nat.add_mul _ _ _

theorem OnLine.add (h : OnLine p q a b c) (k : OnLine p q i j l) :
    OnLine p q (a+i) (b+j) (c+l) := by
  unfold OnLine at *
  rw [Nat.mul_add,h,k]
  ring

theorem OnLine.scale (h : OnLine p q a b c) (v : ℕ) :
    OnLine p q (v*a) (v*b) (v*c) := by
  unfold OnLine at *
  rw [mul_left_comm,h]
  ring

theorem OnLine.sub (h : OnLine p q a b c) (k : OnLine p q i j l)
    (ha : i≤a) (hb : j≤b) (hc : l≤c) :
    OnLine p q (a-i) (b-j) (c-l) := by
  unfold OnLine at *
  have hp := Nat.mul_le_mul_left p ha
  have hq := Nat.mul_le_mul_left q hc
  rw [Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
  omega

theorem OnLine.cut (h : OnLine p q a b c) (k : OnLine p q i j l) :
    BelowLine p q (a-i) (b-j) (c-l) := by
  unfold BelowLine
  rw [Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
  omega

theorem BelowLine.add (h : BelowLine p q a b c) (k : BelowLine p q i j l) :
    BelowLine p q (a+i) (b+j) (c+l) := by
  unfold BelowLine at *
  rw [Nat.mul_add,Nat.mul_add p,Nat.mul_add q]
  omega

theorem BelowLine.strict (h : BelowLine p q a b c) (k : OnLine p q i j l)
    (hp : 0<p+q) (ha : a < i) (hc : c < l) : b < j := by
  have h₁ := Nat.mul_le_mul_left p ha
  have h₂ := Nat.mul_le_mul_left q hc
  rw [Nat.mul_succ] at h₁ h₂
  refine Nat.lt_of_mul_lt_mul_left (show (p+q)*b < (p+q)*j from ?_)
  unfold OnLine at k
  unfold BelowLine at h
  omega

end Scalar7109.Window
end
end

section

noncomputable section
namespace Scalar7109.Window
open Scalar7109.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {L D P Q : ℕ}

theorem OnLine.right (h : OnLine p q a b c) (d : ℕ) :
    OnLine p q (a*d) (b*d) (c*d) := by simpa only [mul_comm d] using h.scale d

theorem OnLine.columns (h : OnLine p q i j l) (a w d : ℕ) :
    BelowLine p q (Contact.columns a w w d i) (Contact.columns a w w d j)
      (Contact.columns a w w d l) := by
  simp only [Contact.columns,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => h.cut (OnLine.fixed p q (d*x.degree))

def allowed (d L m e : ℕ) :=
  d≤178344 ∧ e*(L+178344-d)+L≤m*178344

theorem allowed.mono (h : allowed d L m e) (hi : i≤L) : allowed d i m e := by
  exact ⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩

theorem allowed.fee (h : allowed d L m e) : e*(L+178344-d)≤m*178344 :=
  (Nat.le_add_right _ _).trans h.2

theorem allowed.limit (h : allowed d L m e) : L≤Contact.limitAt d L m e := by
  have := h.2
  unfold Contact.limitAt
  omega

theorem OnLine.limits (h : OnLine p q i j l) (g : OnLine p q a b c)
    (hi : allowed a i m e) (hj : allowed b j m e) (hl : allowed c l m e) :
    OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e) := by
  have he := (h.add (OnLine.fixed p q 178344)).sub g (hi.1.trans (Nat.le_add_left _ _))
    (hj.1.trans (Nat.le_add_left _ _)) (hl.1.trans (Nat.le_add_left _ _))
  exact (OnLine.fixed p q _).sub (he.scale e) hi.fee hj.fee hl.fee

def relaxed (d L b u a w m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  262144*δ+Contact.columns (a-b) (w-u) (w-u) d (n-L)+d*degBox a w < n*sizeBox a w

theorem relaxed.sound {δ : ℕ} (h : relaxed d L b u a w m e δ) :
    Contact.Gain d L b u a w m e δ :=
  Nat.lt_of_add_lt_add_right (lt_of_lt_of_le h (linear_lower a w d _))

theorem interpolate {δ : ℕ} (h₁ : relaxed d i b u a w m e δ)
    (h₂ : relaxed d l b u a w m e δ) (h₃ : allowed d l m e) (hi : i≤j) (hl : j≤l) :
    Contact.Gain d j b u a w m e δ := by
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hr := (((OnLine.fixed p q (262144*δ)).below.add
    (he.columns (a-b) (w-u) d)).add (OnLine.fixed p q (d*degBox a w)).below)
  exact relaxed.sound (hr.strict (hx.right _) hp h₁ h₂)

end Scalar7109.Window
end
end

section

noncomputable section
namespace Scalar7109.Window
open Scalar7109.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ L : ℕ}

def endTest (d L b u a w m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  decide (0<d ∧ w≤a ∧ w-u≤a-b ∧ d*(w-u)≤n-L ∧
    262144*δ+columnsFast (a-b) (w-u) d (n-L)+d*degFast a w < n*massFast a w)

theorem end_sound (h : endTest d L b u a w m e δ=true) : relaxed d L b u a w m e δ := by
  simp only [endTest,decide_eq_true_eq] at h
  obtain ⟨hd,ha,ht,hw,he⟩ := h
  unfold relaxed
  dsimp only
  rw [columns_fast hd ht hw,deg_fast ha,mass_fast ha]
  exact he

structure Step where
  total : ℕ
  width : ℕ
  depth : ℕ
  step : ℕ
  high : ℕ
  toll : ℕ

def Step.passes (d b u n i : ℕ) (x : Step) :=
  let a := x.total
  let w := x.width
  let m := x.depth
  let e := x.step
  let j := x.high
  let δ := x.toll
  decide (d≤178344 ∧ e*(j+178344-d)+j ≤ m*178344 ∧ Tests.Below b u (a+b) (w+u) n) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def usable (d b u n L : ℕ) :=
  ∃ a w m e δ,Contact.Meter b u a w m e δ ∧ Contact.Gain d L b u a w m e δ ∧
    Tests.Below b u (a+b) (w+u) n

theorem Step.sound {x : Step} (h : x.passes d b u n i=true) (hi : i≤L) (hl : L≤x.high) :
    usable d b u n L := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩ := h
  exact ⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩

def schedule (d b u n : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178344 < i)
  | i,x::xs => x.passes d b u n i && schedule d b u n (x.high+1) xs

theorem schedule_sound {xs : List Step} (h : schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178344) : usable d b u n L := by
  induction xs generalizing i with
  | nil =>
    rw [schedule,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [schedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.sound h.1 hi hx
    exact ih h.2 (by omega)

def gridTest (d b u n : ℕ) (xs : List Step) :=
  decide (Tests.Below b u (92+b) (39+u) n) && schedule d b u n (d*b) xs

theorem grid_sound {xs : List Step} (h : gridTest d b u n xs=true) :
    Contact.GridCertificate d b u n := by
  rw [gridTest,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,fun _ hi hl => schedule_sound h.2 hi hl⟩

end Scalar7109.Window
end
end

namespace Scalar7109.Window
open Scalar7109.Biv
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 24000 in
theorem terminal11 : Contact.GridCertificate 131071 11 4 14000000000000000 :=
  grid_sound (xs:=[
    ⟨19406,9115,18743,506,1535489,3205699317597581⟩,
    ⟨19388,9267,19074,515,1629198,3429909116711181⟩,
    ⟨4653,2463,4622,122,1731449,14547904598273⟩,
    ⟨5525,3063,5506,139,1833699,33019187224620⟩,
    ⟨860,513,876,22,1989041,23581432530⟩,
    ⟨1326,833,1369,33,2144382,156865943823⟩,
    ⟨772,516,825,19,2500000,22498441239⟩,
    ⟨772,516,825,17,2675160,24330820500⟩]) (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 24000 in
theorem terminal5 : Contact.GridCertificate 131071 5 5 14000000000000000 :=
  grid_sound (xs:=[
    ⟨12612,4537,10591,278,807625,291487751895443⟩,
    ⟨7931,2912,6777,176,883761,49302625374620⟩,
    ⟨7931,2912,6827,177,959896,50112191910236⟩,
    ⟨9149,3472,7927,203,1020571,96008397350343⟩,
    ⟨14245,5415,12371,304,1081245,577491301162811⟩,
    ⟨2739,1061,2397,59,1133586,831305033048⟩,
    ⟨7276,2713,6393,153,1185926,39202865748449⟩,
    ⟨4369,1764,3907,98,1234452,6045822227901⟩,
    ⟨2438,1029,2188,54,1282977,648174634834⟩,
    ⟨4153,1667,3733,89,1336664,5037702774704⟩,
    ⟨1588,666,1445,35,1390351,119460108846⟩,
    ⟨1199,527,1095,26,1449025,43310809656⟩,
    ⟨1407,600,1291,30,1507698,78856026602⟩,
    ⟨2042,876,1894,44,1575778,361817297398⟩,
    ⟨1328,595,1236,28,1643857,72002452190⟩,
    ⟨2703,1395,2626,64,1713694,1717876564966⟩,
    ⟨2703,1395,2649,64,1783530,1755005351301⟩]) (by decide +kernel)
end Scalar7109.Window

section
noncomputable section
namespace Scalar7109.Window
open Scalar7109.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}

theorem OnLine.volume_hi (h : OnLine p q i j l) (a w r d : ℕ) :
    BelowLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l) := by
  simp only [volume,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun t _ => h.cut (OnLine.fixed p q (d*t.degree))

theorem OnLine.volume_eq (h : OnLine p q i j l) (r : ℕ)
    (hi : d*a ≤ i) (hj : d*a ≤ j) (hl : d*a ≤ l) :
    OnLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l) := by
  simp only [volume,OnLine,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hd := Nat.mul_le_mul_left d (tile.mp ht).1
  exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)

def entryFee (d L b u a w y r m e δ : ℕ) :=
  volumeTest b u a w y r d (Contact.limitAt d L m e) L δ

def interval (b u d r n i l a w y m e δ : ℕ) :=
  decide ((d≤178344 ∧ e*(l+178344-d)+l≤m*178344) ∧ d*a≤Contact.limitAt d l m e ∧ (a ≤ 170000 ∧ w ≤ 73500)) &&
  meter b u a w y r m e δ &&
  entryFee d i b u a w y r m e δ && entryFee d l b u a w y r m e δ

def canCut (b u d r n j : ℕ) := ∃ a w y m e δ, meter b u a w y r m e δ=true ∧
    advantage b u a w y r d (Contact.limitAt d j m e) j δ ∧ (a ≤ 170000 ∧ w ≤ 73500)

theorem interval_sound (h : interval b u d r n i l a w y m e δ=true)
    (hi : i≤j) (hl : j≤l) : canCut b u d r n j := by
  simp only [interval,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed d l m e at h₃
  refine ⟨_,_,_,_,_,_,hm,?_,hb⟩
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : d*a≤Contact.limitAt d k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
  exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (volume_sound h₁) (volume_sound h₂)

variable {zCap P G U f : ℕ}
theorem OnLine.pairHi (h : OnLine p q i j l) (a w zCap P r d : ℕ) :
    BelowLine p q (volume a w zCap P r d i) (volume a w zCap P r d j) (volume a w zCap P r d l) := by
  simp only [volume,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun t _ => h.cut (OnLine.fixed p q (d*t.degree))

theorem OnLine.pairEq (h : OnLine p q i j l) (zCap P r : ℕ)
    (hi : d*a ≤ i) (hj : d*a ≤ j) (hl : d*a ≤ l) :
    OnLine p q (volume a w zCap P r d i) (volume a w zCap P r d j) (volume a w zCap P r d l) := by
  simp only [volume,OnLine,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hd := Nat.mul_le_mul_left d (tile.mp ht).1
  exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)


def pairTest (G r i l a w zCap P y m e δ f U : ℕ) :=
  decide ((131071≤178344 ∧ e*(l+178344-131071)+l≤m*178344) ∧
    131071*a≤Contact.limitAt 131071 l m e ∧ (a ≤ 170000 ∧ w ≤ 73500)) &&
  Four.ticket a w zCap P y G r m e U f l δ &&
  Four.volumeTest a w zCap P y G r (Contact.limitAt 131071 i m e) i δ &&
  Four.volumeTest a w zCap P y G r (Contact.limitAt 131071 l m e) l δ

def canPair (G r j : ℕ) := ∃ a w zCap P y m e U f δ,
    Four.ticket a w zCap P y G r m e U f j δ=true ∧
    Four.advantage a w zCap P y G r (Contact.limitAt 131071 j m e) j δ ∧
    (a ≤ 170000 ∧ w ≤ 73500)

theorem pair_sound (h : pairTest G r i l a w zCap P y m e δ f U=true)
    (hi : i≤j) (hl : j≤l) : canPair G r j := by
  simp only [pairTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed 131071 l m e at h₃
  refine ⟨a,w,zCap,P,y,m,e,U,f,δ,?_,?_,hb⟩
  · rw [Four.ticket,Bool.and_eq_true,decide_eq_true_eq] at hm ⊢
    refine ⟨hm.1,hm.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right f ?_) _)⟩
    split <;> omega
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q 131071) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : 131071*a≤Contact.limitAt 131071 k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.pairHi (a-10) (w-4) (zCap-1) (P-r) (a+w-y-G) 131071)
  exact hr.strict (hx.pairEq (w:=w) zCap P (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (Four.volume_sound h₁) (Four.volume_sound h₂)

set_option maxHeartbeats 48000000 in
theorem rows10p1 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 10 1 j := by
  by_cases h1328710 : j ≤ 1328710
  · exact pair_sound (i:=1310710) (l:=1328710) (a:=110243) (w:=49655) (zCap:=13799) (P:=23177) (y:=16616) (m:=104053) (e:=2985) (δ:=2796520659419429197) (f:=0) (U:=2796520659419429197) (by decide +kernel) (by omega) (by omega)
  by_cases h1346711 : j ≤ 1346711
  · exact pair_sound (i:=1328711) (l:=1346711) (a:=109622) (w:=49712) (zCap:=13769) (P:=23222) (y:=16670) (m:=103889) (e:=2984) (δ:=2791786791371722500) (f:=0) (U:=2791786791371722500) (by decide +kernel) (by omega) (by omega)
  by_cases h1364712 : j ≤ 1364712
  · exact pair_sound (i:=1346712) (l:=1364712) (a:=111602) (w:=51127) (zCap:=14374) (P:=23846) (y:=17269) (m:=106255) (e:=3061) (δ:=3087210490692185015) (f:=0) (U:=3087210490692185015) (by decide +kernel) (by omega) (by omega)
  by_cases h1382713 : j ≤ 1382713
  · exact pair_sound (i:=1364713) (l:=1382713) (a:=105951) (w:=48948) (zCap:=13850) (P:=22817) (y:=16342) (m:=101313) (e:=2924) (δ:=2571304201860242746) (f:=0) (U:=2571304201860242746) (by decide +kernel) (by omega) (by omega)
  by_cases h1400714 : j ≤ 1400714
  · exact pair_sound (i:=1382714) (l:=1400714) (a:=111011) (w:=51755) (zCap:=15707) (P:=24237) (y:=17393) (m:=105051) (e:=2890) (δ:=3192027578866860224) (f:=0) (U:=3192027578866860224) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1400715) (l:=1405500) (a:=109938) (w:=52089) (zCap:=16062) (P:=24256) (y:=18055) (m:=104332) (e:=2889) (δ:=3179259308367221047) (f:=0) (U:=3179259308367221047) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 48000000 in
theorem rows10p2 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 10 2 j := by
  by_cases h1320210 : j ≤ 1320210
  · exact pair_sound (i:=1310710) (l:=1320210) (a:=105125) (w:=47178) (zCap:=13093) (P:=18872) (y:=15935) (m:=98562) (e:=2778) (δ:=2272079053431083467) (f:=0) (U:=2272079053431083467) (by decide +kernel) (by omega) (by omega)
  by_cases h1329711 : j ≤ 1329711
  · exact pair_sound (i:=1320211) (l:=1329711) (a:=109431) (w:=49180) (zCap:=13700) (P:=19675) (y:=16395) (m:=102788) (e:=2896) (δ:=2686626089937805343) (f:=0) (U:=2686626089937805343) (by decide +kernel) (by omega) (by omega)
  by_cases h1339212 : j ≤ 1339212
  · exact pair_sound (i:=1329712) (l:=1339212) (a:=109898) (w:=49493) (zCap:=13763) (P:=19797) (y:=16577) (m:=103424) (e:=2914) (δ:=2754054492104556477) (f:=0) (U:=2754054492104556477) (by decide +kernel) (by omega) (by omega)
  by_cases h1348713 : j ≤ 1348713
  · exact pair_sound (i:=1339213) (l:=1348713) (a:=110411) (w:=49801) (zCap:=13733) (P:=19921) (y:=16539) (m:=104096) (e:=2932) (δ:=2823363984703922404) (f:=0) (U:=2823363984703922404) (by decide +kernel) (by omega) (by omega)
  by_cases h1358214 : j ≤ 1358214
  · exact pair_sound (i:=1348714) (l:=1358214) (a:=108817) (w:=49204) (zCap:=13509) (P:=19684) (y:=16350) (m:=102797) (e:=2896) (δ:=2686393128031104718) (f:=0) (U:=2686393128031104718) (by decide +kernel) (by omega) (by omega)
  by_cases h1367715 : j ≤ 1367715
  · exact pair_sound (i:=1358215) (l:=1367715) (a:=111026) (w:=50303) (zCap:=13642) (P:=20126) (y:=16621) (m:=105082) (e:=2960) (δ:=2931026357228575741) (f:=0) (U:=2931026357228575741) (by decide +kernel) (by omega) (by omega)
  by_cases h1377216 : j ≤ 1377216
  · exact pair_sound (i:=1367716) (l:=1377216) (a:=109617) (w:=49767) (zCap:=13692) (P:=19907) (y:=16366) (m:=103949) (e:=2928) (δ:=2810717012436346996) (f:=0) (U:=2810717012436346996) (by decide +kernel) (by omega) (by omega)
  by_cases h1386717 : j ≤ 1386717
  · exact pair_sound (i:=1377217) (l:=1386717) (a:=111923) (w:=50922) (zCap:=13918) (P:=20369) (y:=16767) (m:=106338) (e:=2995) (δ:=3077824374973638926) (f:=0) (U:=3077824374973638926) (by decide +kernel) (by omega) (by omega)
  by_cases h1396218 : j ≤ 1396218
  · exact pair_sound (i:=1386718) (l:=1396218) (a:=109428) (w:=50083) (zCap:=16489) (P:=20039) (y:=16529) (m:=102892) (e:=2776) (δ:=2879365657291056055) (f:=0) (U:=2879365657291056055) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1396219) (l:=1405500) (a:=110241) (w:=50559) (zCap:=16629) (P:=20353) (y:=16787) (m:=103764) (e:=2792) (δ:=2990841466620537332) (f:=0) (U:=2990841466620537332) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 48000000 in
theorem rows11p2 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 11 2 j := by
  by_cases h1320210 : j ≤ 1320210
  · exact pair_sound (i:=1310710) (l:=1320210) (a:=110999) (w:=49419) (zCap:=13439) (P:=19772) (y:=17156) (m:=103929) (e:=2915) (δ:=2774800330399296028) (f:=0) (U:=2774800330399296028) (by decide +kernel) (by omega) (by omega)
  by_cases h1329711 : j ≤ 1329711
  · exact pair_sound (i:=1320211) (l:=1329711) (a:=110259) (w:=49301) (zCap:=13471) (P:=19723) (y:=16915) (m:=103463) (e:=2905) (δ:=2736628976689673178) (f:=0) (U:=2736628976689673178) (by decide +kernel) (by omega) (by omega)
  by_cases h1339212 : j ≤ 1339212
  · exact pair_sound (i:=1329712) (l:=1339212) (a:=108718) (w:=48858) (zCap:=13287) (P:=19543) (y:=16917) (m:=102253) (e:=2875) (δ:=2622156066306152238) (f:=0) (U:=2622156066306152238) (by decide +kernel) (by omega) (by omega)
  by_cases h1348713 : j ≤ 1348713
  · exact pair_sound (i:=1339213) (l:=1348713) (a:=111715) (w:=50363) (zCap:=14138) (P:=20146) (y:=17179) (m:=105290) (e:=2962) (δ:=2960996309935225136) (f:=0) (U:=2960996309935225136) (by decide +kernel) (by omega) (by omega)
  by_cases h1358214 : j ≤ 1358214
  · exact pair_sound (i:=1348714) (l:=1358214) (a:=106751) (w:=48288) (zCap:=13526) (P:=19316) (y:=16465) (m:=100821) (e:=2838) (δ:=2494666671423337673) (f:=0) (U:=2494666671423337673) (by decide +kernel) (by omega) (by omega)
  by_cases h1367715 : j ≤ 1367715
  · exact pair_sound (i:=1358215) (l:=1367715) (a:=111471) (w:=50509) (zCap:=13673) (P:=20205) (y:=17170) (m:=105473) (e:=2968) (δ:=2979189951745494355) (f:=0) (U:=2979189951745494355) (by decide +kernel) (by omega) (by omega)
  by_cases h1377216 : j ≤ 1377216
  · exact pair_sound (i:=1367716) (l:=1377216) (a:=111064) (w:=50428) (zCap:=13794) (P:=20171) (y:=17024) (m:=105292) (e:=2963) (δ:=2962031691610035425) (f:=0) (U:=2962031691610035425) (by decide +kernel) (by omega) (by omega)
  by_cases h1386717 : j ≤ 1386717
  · exact pair_sound (i:=1377217) (l:=1386717) (a:=111218) (w:=50594) (zCap:=13889) (P:=20239) (y:=16996) (m:=105627) (e:=2971) (δ:=3002246670108582460) (f:=0) (U:=3002246670108582460) (by decide +kernel) (by omega) (by omega)
  by_cases h1396218 : j ≤ 1396218
  · exact pair_sound (i:=1386718) (l:=1396218) (a:=109178) (w:=49969) (zCap:=16498) (P:=19997) (y:=16779) (m:=102628) (e:=2766) (δ:=2854322581153792328) (f:=0) (U:=2854322581153792328) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1396219) (l:=1405500) (a:=111031) (w:=50922) (zCap:=16940) (P:=20499) (y:=17018) (m:=104475) (e:=2808) (δ:=3078899755070177657) (f:=0) (U:=3078899755070177657) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 48000000 in
theorem rows12p2 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 12 2 j := by
  by_cases h1328710 : j ≤ 1328710
  · exact pair_sound (i:=1310710) (l:=1328710) (a:=108750) (w:=48277) (zCap:=13177) (P:=19311) (y:=17888) (m:=101902) (e:=2848) (δ:=2551453722665240946) (f:=0) (U:=2551453722665240946) (by decide +kernel) (by omega) (by omega)
  by_cases h1346711 : j ≤ 1346711
  · exact pair_sound (i:=1328711) (l:=1346711) (a:=107716) (w:=48219) (zCap:=13310) (P:=19288) (y:=17461) (m:=101355) (e:=2839) (δ:=2517876946758059295) (f:=0) (U:=2517876946758059295) (by decide +kernel) (by omega) (by omega)
  by_cases h1364712 : j ≤ 1364712
  · exact pair_sound (i:=1346712) (l:=1364712) (a:=109401) (w:=49227) (zCap:=13503) (P:=19691) (y:=17644) (m:=103331) (e:=2896) (δ:=2725361188803101051) (f:=0) (U:=2725361188803101051) (by decide +kernel) (by omega) (by omega)
  by_cases h1382713 : j ≤ 1382713
  · exact pair_sound (i:=1364713) (l:=1382713) (a:=111773) (w:=50755) (zCap:=14054) (P:=20302) (y:=17936) (m:=106033) (e:=2979) (δ:=3049486216082377869) (f:=0) (U:=3049486216082377869) (by decide +kernel) (by omega) (by omega)
  by_cases h1400714 : j ≤ 1400714
  · exact pair_sound (i:=1382714) (l:=1400714) (a:=110903) (w:=50700) (zCap:=16201) (P:=20280) (y:=17582) (m:=104330) (e:=2811) (δ:=3036793407756671222) (f:=0) (U:=3036793407756671222) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1400715) (l:=1405500) (a:=107972) (w:=49479) (zCap:=16272) (P:=19929) (y:=17219) (m:=101559) (e:=2726) (δ:=2749709143157009829) (f:=0) (U:=2749709143157009829) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 48000000 in
theorem rows13p1 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 13 1 j := by
  by_cases h1328710 : j ≤ 1328710
  · exact pair_sound (i:=1310710) (l:=1328710) (a:=111169) (w:=49625) (zCap:=13690) (P:=23237) (y:=23225) (m:=103275) (e:=2796) (δ:=2837164231929188016) (f:=11734690347008721) (U:=2842225864625749131) (by decide +kernel) (by omega) (by omega)
  by_cases h1346711 : j ≤ 1346711
  · exact pair_sound (i:=1328711) (l:=1346711) (a:=111224) (w:=49916) (zCap:=13729) (P:=23295) (y:=22396) (m:=103714) (e:=2811) (δ:=2892892270998266507) (f:=12053791312752597) (U:=2897263830323240623) (by decide +kernel) (by omega) (by omega)
  by_cases h1364712 : j ≤ 1364712
  · exact pair_sound (i:=1346712) (l:=1364712) (a:=107432) (w:=48573) (zCap:=13531) (P:=22638) (y:=20877) (m:=100578) (e:=2731) (δ:=2577366059272120423) (f:=10835070676357633) (U:=2580551597495759183) (by decide +kernel) (by omega) (by omega)
  by_cases h1382713 : j ≤ 1382713
  · exact pair_sound (i:=1364713) (l:=1382713) (a:=111834) (w:=50738) (zCap:=14247) (P:=23654) (y:=20982) (m:=105067) (e:=2853) (δ:=3071849394935275293) (f:=12938725391036974) (U:=3074764931849523012) (by decide +kernel) (by omega) (by omega)
  by_cases h1400714 : j ≤ 1400714
  · exact pair_sound (i:=1382714) (l:=1400714) (a:=111666) (w:=51057) (zCap:=14359) (P:=23701) (y:=20023) (m:=105345) (e:=2867) (δ:=3124011035075673738) (f:=13274318072527661) (U:=3126090666762535304) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1400715) (l:=1405500) (a:=102701) (w:=46970) (zCap:=13360) (P:=22019) (y:=18081) (m:=96952) (e:=2636) (δ:=2245084138979507861) (f:=9501395919477807) (U:=2246399214465295875) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 48000000 in
theorem rows13p2 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 13 2 j := by
  by_cases h1320210 : j ≤ 1320210
  · exact pair_sound (i:=1310710) (l:=1320210) (a:=111329) (w:=48527) (zCap:=13088) (P:=19412) (y:=18932) (m:=102607) (e:=2710) (δ:=2687778914704819010) (f:=10476364817543554) (U:=2692637477555630863) (by decide +kernel) (by omega) (by omega)
  by_cases h1329711 : j ≤ 1329711
  · exact pair_sound (i:=1320211) (l:=1329711) (a:=111437) (w:=49429) (zCap:=16218) (P:=19951) (y:=19316) (m:=103071) (e:=2742) (δ:=2834459692697723241) (f:=11294458494746145) (U:=2839288308086300473) (by decide +kernel) (by omega) (by omega)
  by_cases h1339212 : j ≤ 1339212
  · exact pair_sound (i:=1329712) (l:=1339212) (a:=109023) (w:=48511) (zCap:=15938) (P:=19584) (y:=18899) (m:=101031) (e:=2689) (δ:=2623063686902188623) (f:=10487719568826644) (U:=2627167293637014206) (by decide +kernel) (by omega) (by omega)
  by_cases h1348713 : j ≤ 1348713
  · exact pair_sound (i:=1339213) (l:=1348713) (a:=108149) (w:=48375) (zCap:=15879) (P:=19522) (y:=18724) (m:=100440) (e:=2677) (δ:=2576690408814014226) (f:=10359324792813789) (U:=2580368320032532213) (by decide +kernel) (by omega) (by omega)
  by_cases h1358214 : j ≤ 1358214
  · exact pair_sound (i:=1348714) (l:=1358214) (a:=109748) (w:=49408) (zCap:=16274) (P:=19929) (y:=18996) (m:=102160) (e:=2728) (δ:=2778844231377824077) (f:=11244434288823736) (U:=2782428849484981634) (by decide +kernel) (by omega) (by omega)
  by_cases h1367715 : j ≤ 1367715
  · exact pair_sound (i:=1358215) (l:=1367715) (a:=111332) (w:=50333) (zCap:=16583) (P:=20306) (y:=19263) (m:=103849) (e:=2776) (δ:=2979164861251650537) (f:=12091828873002795) (U:=2982581371188805577) (by decide +kernel) (by omega) (by omega)
  by_cases h1377216 : j ≤ 1377216
  · exact pair_sound (i:=1367716) (l:=1377216) (a:=109980) (w:=50033) (zCap:=16272) (P:=20182) (y:=19024) (m:=102827) (e:=2754) (δ:=2883862605742618529) (f:=11765255866860122) (U:=2886760430127519795) (by decide +kernel) (by omega) (by omega)
  by_cases h1386717 : j ≤ 1386717
  · exact pair_sound (i:=1377217) (l:=1386717) (a:=111236) (w:=50730) (zCap:=16750) (P:=20453) (y:=19251) (m:=104194) (e:=2791) (δ:=3044443558847824429) (f:=12394953049580969) (U:=3047047244168214083) (by decide +kernel) (by omega) (by omega)
  by_cases h1396218 : j ≤ 1396218
  · exact pair_sound (i:=1386718) (l:=1396218) (a:=111680) (w:=51075) (zCap:=16733) (P:=20592) (y:=19156) (m:=104815) (e:=2809) (δ:=3122572940693124120) (f:=12725450297766747) (U:=3124784836226944241) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1396219) (l:=1405500) (a:=103299) (w:=47302) (zCap:=15550) (P:=19069) (y:=17786) (m:=97115) (e:=2602) (δ:=2299714085869741730) (f:=9341679628176846) (U:=2301007055237528673) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 48000000 in
theorem rows14p1 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 14 1 j := by
  by_cases h1328710 : j ≤ 1328710
  · exact pair_sound (i:=1310710) (l:=1328710) (a:=111984) (w:=49903) (zCap:=13406) (P:=24950) (y:=24949) (m:=104323) (e:=2800) (δ:=2945543001124337580) (f:=11675599347467289) (U:=2950579145552652432) (by decide +kernel) (by omega) (by omega)
  by_cases h1346711 : j ≤ 1346711
  · exact pair_sound (i:=1328711) (l:=1346711) (a:=111991) (w:=49922) (zCap:=13659) (P:=24959) (y:=24958) (m:=104249) (e:=2800) (δ:=2948301373015441132) (f:=11710437352534522) (U:=2952548407851180886) (by decide +kernel) (by omega) (by omega)
  by_cases h1364712 : j ≤ 1364712
  · exact pair_sound (i:=1346712) (l:=1364712) (a:=111993) (w:=50336) (zCap:=13680) (P:=25165) (y:=25163) (m:=104596) (e:=2815) (δ:=3013993762527228736) (f:=12045808688034936) (U:=3017535260793050347) (by decide +kernel) (by omega) (by omega)
  by_cases h1382713 : j ≤ 1382713
  · exact pair_sound (i:=1364713) (l:=1382713) (a:=111266) (w:=50391) (zCap:=14019) (P:=25193) (y:=25189) (m:=104321) (e:=2812) (δ:=3009271571169769971) (f:=12063246971188126) (U:=3011989832883133933) (by decide +kernel) (by omega) (by omega)
  by_cases h1400714 : j ≤ 1400714
  · exact pair_sound (i:=1382714) (l:=1400714) (a:=110964) (w:=50670) (zCap:=14070) (P:=25333) (y:=25326) (m:=104448) (e:=2820) (δ:=3048459605263423717) (f:=12292117670045415) (U:=3050385359736503761) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1400715) (l:=1405500) (a:=104237) (w:=47684) (zCap:=13211) (P:=22897) (y:=22890) (m:=98260) (e:=2658) (δ:=2383863105414961354) (f:=9687613086746365) (U:=2385203954969505491) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 48000000 in
theorem rows14p2 (hi : 1310710 ≤ j) (hl : j ≤ 1405500) : canPair 14 2 j := by
  by_cases h1320210 : j ≤ 1320210
  · exact pair_sound (i:=1310710) (l:=1320210) (a:=109738) (w:=48942) (zCap:=13093) (P:=24470) (y:=24468) (m:=102248) (e:=2745) (δ:=2719926909631791122) (f:=10790756979916258) (U:=2724931276309339947) (by decide +kernel) (by omega) (by omega)
  by_cases h1329711 : j ≤ 1329711
  · exact pair_sound (i:=1320211) (l:=1329711) (a:=111693) (w:=49853) (zCap:=13603) (P:=24925) (y:=24922) (m:=104043) (e:=2795) (δ:=2926893718838093345) (f:=11640811423950736) (U:=2931870407291405291) (by decide +kernel) (by omega) (by omega)
  by_cases h1339212 : j ≤ 1339212
  · exact pair_sound (i:=1329712) (l:=1339212) (a:=111652) (w:=49965) (zCap:=13718) (P:=24981) (y:=24978) (m:=103974) (e:=2797) (δ:=2936492134472335864) (f:=11742023330710512) (U:=2941086521813088686) (by decide +kernel) (by omega) (by omega)
  by_cases h1348713 : j ≤ 1348713
  · exact pair_sound (i:=1339213) (l:=1348713) (a:=111652) (w:=49965) (zCap:=13718) (P:=24981) (y:=24978) (m:=103974) (e:=2797) (δ:=2936917705775379537) (f:=11742023330710512) (U:=2941086521813088686) (by decide +kernel) (by omega) (by omega)
  by_cases h1358214 : j ≤ 1358214
  · exact pair_sound (i:=1348714) (l:=1358214) (a:=107891) (w:=48506) (zCap:=13343) (P:=24252) (y:=24249) (m:=100659) (e:=2711) (δ:=2593748139050119625) (f:=10402206435257921) (U:=2597064262972803604) (by decide +kernel) (by omega) (by omega)
  by_cases h1367715 : j ≤ 1367715
  · exact pair_sound (i:=1358215) (l:=1367715) (a:=108103) (w:=48834) (zCap:=13387) (P:=24412) (y:=24404) (m:=101070) (e:=2725) (δ:=2648916439318196672) (f:=10655502800939782) (U:=2651927119636876511) (by decide +kernel) (by omega) (by omega)
  by_cases h1377216 : j ≤ 1377216
  · exact pair_sound (i:=1367716) (l:=1377216) (a:=110427) (w:=50138) (zCap:=13888) (P:=25062) (y:=25057) (m:=103470) (e:=2793) (δ:=2927902564903524185) (f:=11821961409967060) (U:=2930814356065470837) (by decide +kernel) (by omega) (by omega)
  by_cases h1386717 : j ≤ 1386717
  · exact pair_sound (i:=1377217) (l:=1386717) (a:=99552) (w:=45319) (zCap:=12364) (P:=22658) (y:=22656) (m:=93451) (e:=2523) (δ:=1949001807586403376) (f:=7864248299606720) (U:=1950653772525010186) (by decide +kernel) (by omega) (by omega)
  by_cases h1396218 : j ≤ 1396218
  · exact pair_sound (i:=1386718) (l:=1396218) (a:=111375) (w:=50873) (zCap:=14040) (P:=25411) (y:=25387) (m:=104763) (e:=2830) (δ:=3089176943819417860) (f:=12477698757074711) (U:=3091345776002744997) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1396219) (l:=1405500) (a:=103217) (w:=47262) (zCap:=13172) (P:=23619) (y:=23612) (m:=97266) (e:=2628) (δ:=2300094682341448977) (f:=9275316285766960) (U:=2301378466447880871) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 48000000 in
theorem rows11p1 (hi : 1311600 ≤ j) (hl : j ≤ 1405500) : canPair 11 1 j := by
  by_cases h1313800 : j ≤ 1313800
  · exact pair_sound (i:=1311600) (l:=1313800) (a:=164585) (w:=73284) (zCap:=20395) (P:=34271) (y:=25660) (m:=154655) (e:=4415) (δ:=13496556770528754557) (f:=0) (U:=13496556770528754557) (by decide +kernel) (by omega) (by omega)
  by_cases h1316001 : j ≤ 1316001
  · exact pair_sound (i:=1313801) (l:=1316001) (a:=162895) (w:=72603) (zCap:=20311) (P:=33939) (y:=25303) (m:=153145) (e:=4373) (δ:=12992557393776207919) (f:=0) (U:=12992557393776207919) (by decide +kernel) (by omega) (by omega)
  by_cases h1327502 : j ≤ 1327502
  · exact pair_sound (i:=1316002) (l:=1327502) (a:=164319) (w:=73476) (zCap:=20475) (P:=34311) (y:=25377) (m:=154872) (e:=4424) (δ:=13600436216139090973) (f:=0) (U:=13600436216139090973) (by decide +kernel) (by omega) (by omega)
  by_cases h1339003 : j ≤ 1339003
  · exact pair_sound (i:=1327503) (l:=1339003) (a:=162684) (w:=73144) (zCap:=20461) (P:=34149) (y:=25159) (m:=153750) (e:=4398) (δ:=13277940432884274702) (f:=0) (U:=13277940432884274702) (by decide +kernel) (by omega) (by omega)
  by_cases h1350504 : j ≤ 1350504
  · exact pair_sound (i:=1339004) (l:=1350504) (a:=160774) (w:=72617) (zCap:=20243) (P:=33964) (y:=24842) (m:=152338) (e:=4361) (δ:=12842671150926800910) (f:=0) (U:=12842671150926800910) (by decide +kernel) (by omega) (by omega)
  by_cases h1362005 : j ≤ 1362005
  · exact pair_sound (i:=1350505) (l:=1362005) (a:=160951) (w:=73130) (zCap:=20532) (P:=34199) (y:=25072) (m:=152939) (e:=4385) (δ:=13124294019220016275) (f:=0) (U:=13124294019220016275) (by decide +kernel) (by omega) (by omega)
  by_cases h1373506 : j ≤ 1373506
  · exact pair_sound (i:=1362006) (l:=1373506) (a:=160848) (w:=73400) (zCap:=20527) (P:=34188) (y:=25070) (m:=153258) (e:=4399) (δ:=13258892705310217817) (f:=0) (U:=13258892705310217817) (by decide +kernel) (by omega) (by omega)
  by_cases h1385007 : j ≤ 1385007
  · exact pair_sound (i:=1373507) (l:=1385007) (a:=158444) (w:=72596) (zCap:=20272) (P:=33896) (y:=24718) (m:=151349) (e:=4346) (δ:=12648642963292047547) (f:=0) (U:=12648642963292047547) (by decide +kernel) (by omega) (by omega)
  by_cases h1396508 : j ≤ 1396508
  · exact pair_sound (i:=1385008) (l:=1396508) (a:=156079) (w:=71363) (zCap:=19899) (P:=33305) (y:=23979) (m:=147244) (e:=4019) (δ:=11907351951948477281) (f:=0) (U:=11907351951948477281) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1396509) (l:=1405500) (a:=156030) (w:=72633) (zCap:=22045) (P:=34021) (y:=24669) (m:=147704) (e:=4055) (δ:=12446287408925409580) (f:=0) (U:=12446287408925409580) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 48000000 in
theorem rows12p1 (hi : 1382450 ≤ j) (hl : j ≤ 1405500) : canPair 12 1 j := by
  by_cases h1384650 : j ≤ 1384650
  · exact pair_sound (i:=1382450) (l:=1384650) (a:=160230) (w:=72997) (zCap:=20324) (P:=34030) (y:=25847) (m:=150742) (e:=4108) (δ:=13069280570500413376) (f:=0) (U:=13069280570500413376) (by decide +kernel) (by omega) (by omega)
  by_cases h1386851 : j ≤ 1386851
  · exact pair_sound (i:=1384651) (l:=1386851) (a:=160188) (w:=73051) (zCap:=20418) (P:=34054) (y:=25801) (m:=150778) (e:=4110) (δ:=13097279193233887497) (f:=0) (U:=13097279193233887497) (by decide +kernel) (by omega) (by omega)
  by_cases h1398352 : j ≤ 1398352
  · exact pair_sound (i:=1386852) (l:=1398352) (a:=160108) (w:=73148) (zCap:=20451) (P:=34130) (y:=25455) (m:=151033) (e:=4116) (δ:=13179553677217669499) (f:=0) (U:=13179553677217669499) (by decide +kernel) (by omega) (by omega)
  exact pair_sound (i:=1398353) (l:=1405500) (a:=154863) (w:=70935) (zCap:=19822) (P:=33035) (y:=24610) (m:=146317) (e:=3990) (δ:=11625695493569252601) (f:=0) (U:=11625695493569252601) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 18000000 in
theorem bridge (hr : 10 ≤ r) (hr' : r ≤ 14) (hi : 1405501 ≤ j) (hl : j ≤ 1425304) :
    canCut 10 4 131071 r 19900000000000000 j := by
  interval_cases r
  · exact interval_sound (i:=1405501) (l:=1425304) (a:=33890) (w:=15838) (y:=5132) (m:=32182) (e:=881) (δ:=28273363372529392) (by decide +kernel) hi hl
  · exact interval_sound (i:=1405501) (l:=1425304) (a:=33828) (w:=15833) (y:=5271) (m:=32120) (e:=879) (δ:=28163982820729563) (by decide +kernel) hi hl
  · exact interval_sound (i:=1405501) (l:=1425304) (a:=34015) (w:=16003) (y:=5597) (m:=32307) (e:=885) (δ:=29109546351019422) (by decide +kernel) hi hl
  · exact interval_sound (i:=1405501) (l:=1425304) (a:=34715) (w:=16109) (y:=5978) (m:=32904) (e:=895) (δ:=30703358174996610) (by decide +kernel) hi hl
  · exact interval_sound (i:=1405501) (l:=1425304) (a:=35463) (w:=16144) (y:=8069) (m:=33495) (e:=900) (δ:=32122664293927110) (by decide +kernel) hi hl

set_option maxHeartbeats 18000000 in
theorem remainder (hi : 1425305 ≤ j) (hl : j ≤ 2496816) :
    usable 131071 10 4 19900000000000000 j :=
  schedule_sound (xs:=[
    ⟨15626,6972,14781,395,1441617,1170020734717451⟩,
    ⟨7125,3365,6814,186,1474242,57437407571471⟩,
    ⟨11101,5402,10761,296,1530138,367912359508530⟩,
    ⟨5522,2634,5386,146,1586034,22049790366910⟩,
    ⟨8738,4522,8577,227,1662604,168338911935286⟩,
    ⟨1637,876,1627,43,1739173,227779815263⟩,
    ⟨9825,5842,9930,256,1863696,387154505574061⟩,
    ⟨1522,931,1565,40,1988219,245203596768⟩,
    ⟨2935,1964,3107,77,2206486,4412035620977⟩,
    ⟨736,485,776,18,2424753,17478698588⟩,
    ⟨15800,8149,15380,269,2496942,2315570123595080⟩]) (by decide +kernel) hi hl

end Scalar7109.Window
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Scalar7109.Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Aster71.Bevel Aster71.Bevel.Flat

theorem window_reject (h : Rich fam jets R H 19900000000000000) (g : Source ρ fam R E)
    (hd : Fits fam 131071) (hb : H.totalDegree=10) (hu : Raw.index H=4)
    (cert : Window.canPair (topSlope H) (Aster71.DoubleCut.topPair H) (altitude 131071 H)) : False := by
  have hd' : pderiv 3 H ≠ 0 := by
    intro hzero
    apply h.full.derivative
    rw [pderiv_map,hzero,map_zero]
  have ht : Aster71.Clipped.endWeight H = 1 := by
    have he := Four.cap_four hu
    have hh : Aster71.Clipped.endWeight H ≠ 0 := by
      rw [Aster71.Clipped.endWeight_eq]
      exact fun hh => hd' (pderiv_eq_zero_of_degreeOf_eq_zero hh)
    omega
  obtain ⟨a,w,zCap,P,y,m,e,U,f,δ,hm,hg,hc⟩ := cert
  choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  have ha : Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩
  have hprec : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := Four.separate ha (grid_inj ρ) hprec IRSProfile.card_index hb hu ht rfl rfl hm hg
  change F ∈ physical k a w w 131071 (limitAt 131071 (altitude 131071 H) m e) at hF
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb₀,hh⟩ := (physical_iff hp).mp hF
  refine (show ¬ 19900000000000000 < 18730000000000000 by decide) (regular_graph h g hb hu hc.1 hc.2 hb₀ hn ?_)
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

theorem slope_gap (g : Source ρ fam R E) (h : Rich fam jets R H 19900000000000000)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hd : Fits fam 131071) :
    Aster71.DoubleCut.topPair H = 1 ∧
    ((topSlope H = 11 ∧ altitude 131071 H < 1311600) ∨
     (topSlope H = 12 ∧ altitude 131071 H < 1382450)) := by
  by_contra hn
  by_cases he : (H.totalDegree+Raw.index H)*178344 ≤ altitude 131071 H
  · have h₁ := (tall_cost h g he (le_refl 131071) hd).le
    rw [hb,hu] at h₁
    exact (Tests.Below.sound (b:=10) (u:=4) (a:=92+10) (w:=39+4)
      (n:=19900000000000000) (by decide +kernel)).not_ge h₁
  have hl := altitude_degree 131071 h.prime.ne_zero
  have hs := slope_range H
  change H.totalDegree ≤ topSlope H ∧ topSlope H ≤ H.totalDegree + Raw.index H at hs
  have ha : 10 ≤ topSlope H := by omega
  have hw : topSlope H ≤ 14 := by omega
  by_cases hsmall : altitude 131071 H ≤ 1405500
  · have hd' : pderiv 3 H ≠ 0 := by
      intro hzero
      apply h.full.derivative
      rw [pderiv_map,hzero,map_zero]
    have ht : Aster71.Clipped.endWeight H = 1 := by
      have he := Four.cap_four hu
      have hh : Aster71.Clipped.endWeight H ≠ 0 := by
        rw [Aster71.Clipped.endWeight_eq]
        exact fun hh => hd' (pderiv_eq_zero_of_degreeOf_eq_zero hh)
      omega
    apply window_reject h g hd hb hu
    rcases Four.topPair_cases hu ht with hp|hp <;> rw [hp] <;>
      interval_cases HG : topSlope H
    · exact Window.rows10p1 (by omega) hsmall
    · exact Window.rows11p1 (by omega) hsmall
    · exact Window.rows12p1 (by omega) hsmall
    · exact Window.rows13p1 (by omega) hsmall
    · exact Window.rows14p1 (by omega) hsmall
    · exact Window.rows10p2 (by omega) hsmall
    · exact Window.rows11p2 (by omega) hsmall
    · exact Window.rows12p2 (by omega) hsmall
    · exact Window.rows13p2 (by omega) hsmall
    · exact Window.rows14p2 (by omega) hsmall
  by_cases hmid : altitude 131071 H ≤ 1425304
  · obtain ⟨a,w,y,m,e,δ,hm,hg,hc⟩ := Window.bridge ha hw (by omega) hmid
    choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
    have hh : Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩
    have ht : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
      fun i => ⟨(hμ i).divides,(hμ i).next⟩
    rw [←hu,←hb] at hm hg
    obtain ⟨F,hF,hn,he⟩ := Aster71.Bevel.Flat.separate hh ht IRSProfile.card_index hm hg
    change F ∈ physical k a w w 131071 (limitAt 131071 (altitude 131071 H) m e) at hF
    have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
    obtain ⟨x,hx⟩ := support_nonempty.mpr hf
    have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
    obtain ⟨hb₀,hh₀⟩ := (physical_iff hp).mp hF
    refine (show ¬ 19900000000000000 < 18730000000000000 by decide)
      (regular_graph h g hb hu hc.1 hc.2 hb₀ hn ?_)
    intro z hz h₁ h₂
    obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
    exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
      hs hc hμ he h₁ h₂ hh₀
  have hx := Window.remainder (j:=altitude 131071 H) (by omega) (by omega)
  have hx : Window.usable 131071 H.totalDegree (Raw.index H) 19900000000000000
      (altitude 131071 H) := by rw [hb,hu];exact hx
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ := hx
  exact hc.sound.not_ge (grid_cost h g hd hm hg).le

end Scalar7109.Contact
end
end
end ScalarWindows

section ScalarBonus
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Bevel.Extra
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census DoubleCut
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z L N δ : ℕ}
  {F G H Q R : Form k} {x : Shape}

/-- High-index monomials have lower degree after evaluating at actual jets. -/
def room (k : Type) [Field k] (a w z p L d n i : ℕ) :=
  seriesSpace k (tiles a w z p L) (fun x => n+(if ord x < i then 0 else i)-d*x.degree)

instance finiteRoom : Module.Finite k (room k a w z p L d n i) := space_finite

theorem mem_room : F ∈ room k a w z p L d n i ↔ ∀ x ∈ F.support,
    x ∈ tiles a w z p L ∧ (F.coeff x).natDegree+d*x.degree < n+(if ord x < i then 0 else i) := by
  rw [room,series_mem]
  exact forall_congr' fun x => forall_congr' fun _ => and_congr_right' (by omega)

theorem room_le : room k a w z p L d n i ≤ stock k a w z p L d (n+i) := by
  intro F h
  apply stock_mem.mpr
  intro x hx
  have hh := mem_room.mp h x hx
  exact ⟨hh.1,by split at hh <;> omega⟩

theorem room_dim (k : Type) [Field k] (hd : d*a ≤ n) :
    volume a w z p L d (n+i) ≤ finrank k (room k a w z p L d n i) + i*Biv.sizeBox a (i-1) := by
  rw [room,series_dim,volume,Biv.sizeBox]
  let T := tiles a w z p L
  have hc : T.filter (fun x => ord x < i) ⊆ Contact.entries a (i-1) (i-1) := by
    intro x hx
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    refine entry.mpr ⟨(tile.mp hx).1,by omega,?_⟩
    rw [ord_eq] at hi
    omega
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left i (Finset.card_le_card hc)) _)
  rw [mul_comm i,←smul_eq_mul,←sum_const,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have := (Nat.mul_le_mul_left d (tile.mp hx).1).trans hd
  split <;> omega

theorem state_cap {P : Polynomial k} (hp : P.natDegree ≤ d) (hd : 3 ≤ d) (i : Coord) :
    (state P i).natDegree+i.val ≤ d := by
  have ht (Q : Polynomial k) := Polynomial.natDegree_derivative_le Q
  have ht₁ := ht P
  have ht₂ := ht (Polynomial.derivative P)
  have ht₃ := ht (Polynomial.derivative (Polynomial.derivative P))
  fin_cases i <;> simp [state] <;> omega

theorem evaluate {P : Polynomial k} (hp : P.natDegree ≤ d) (hd : 3 ≤ d)
    (hF : F ∈ room k a w z p L d n i) (hn : 0<n) :
    (eval (state P) F).natDegree < n := by
  apply Nat.lt_of_le_pred hn
  rw [Nat.pred_eq_sub_one]
  conv => lhs;rw [F.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx
  rw [eval_monomial,Finsupp.prod]
  have hy : (∏ j ∈ x.support,state P j ^ x j).natDegree + ord x ≤ d*x.degree := by
    have h₀ := Polynomial.natDegree_prod_le x.support (fun j => state P j ^ x j)
    refine (Nat.add_le_add_right h₀ _).trans ?_
    rw [Finsupp.degree_eq_sum,mul_sum,ord,Finsupp.weight_apply,Finsupp.sum,←sum_add_distrib]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (subset_univ x.support))
    apply Finset.sum_le_sum
    intro j _
    rw [smul_eq_mul,mul_comm d]
    refine le_trans (Nat.add_le_add_right (Polynomial.natDegree_pow_le ..) _) ?_
    rw [←mul_add]
    exact Nat.mul_le_mul_left _ (state_cap hp hd j)
  refine Polynomial.natDegree_mul_le.trans ?_
  have := (mem_room.mp hF x hx).2
  split at this <;> omega

theorem small_in (hw : i ≤ w) (hz : i ≤ 3*z) (hp : i ≤ 2*p) (hL : a+i ≤ L) :
    physical k a i i d n ≤ stock k a w z p L d n := by
  intro F hF
  refine stock_mem.mpr fun x hx => ?_
  obtain ⟨ht,hn⟩ := phys_mem.mp hF x hx
  have ⟨ha,hi,_⟩ := entry.mp ht
  refine ⟨tile.mpr ⟨ha,hi.trans hw,?_⟩,hn⟩
  rw [ord_eq] at hi
  omega

theorem low_multiple (hH : H ≠ 0) (hu : Raw.index H = 4) (hi : 5 ≤ i)
    (hQ : Q ∈ physical k b (i-5) (i-5) d N)
    (hF : H*Q ∈ room k a w z p L d n i) :
    Q ∈ physical k b (i-5) (i-5) d (n-altitude d H) := by
  by_cases hv : Q=0
  · rw [hv];exact zero_mem _
  have hh := mul_ne_zero hH hv
  have hl : Raw.index (H*Q) < i := by
    rw [index_mul hH hv,hu]
    have := (full_box.mp (phys_le hQ)).2
    omega
  have hm : altitude d (H*Q) < n := by
    obtain ⟨x,hx⟩ := support_nonempty.mpr hh
    have hc (y : Shape) (hy : y ∈ (H*Q).support) :
        ((H*Q).coeff y).natDegree+d*y.degree < n := by
      have ho : ord y < i := (show ord y ≤ Raw.index (H*Q) from Finset.le_sup
        (f:=Finsupp.weight Fin.val) hy).trans_lt hl
      simpa only [if_pos ho,add_zero] using (mem_room.mp hF y hy).2
    have := hc x hx
    have hs : altitude d (H*Q) ≤ n-1 := altitude_iff.mpr fun y hy => by have := hc y hy;omega
    omega
  rw [altitude_mul hH hv] at hm
  exact (physical_iff (by omega)).mpr ⟨phys_le hQ,by omega⟩

theorem defect (hH : H ≠ 0) (hb : H.totalDegree = 10) (hu : Raw.index H=4)
    (ht : Clipped.endWeight H = 1) (hr : topPair H = 1) (hs : topSlope H=11)
    (hi : 5 ≤ i) (hw : i ≤ w) (hz : i ≤ 3*z) (hp : i ≤ 2*p) (hL : a+i+11 ≤ L)
    (hn : altitude d H ≤ n)
    (V : Submodule k (Form k)) [Module.Finite k V] (hv : V ≤ room k a w z p L d n i)
    (hV : ∀ F ∈ V,H ∣ F) :
    finrank k V + Contact.columns (a-10) (i-5) (i-5) d (n+i-altitude d H) ≤
      volume (a-10) (w-4) (z-1) (p-1) (L-11) d (n+i-altitude d H) +
      Contact.columns (a-10) (i-5) (i-5) d (n-altitude d H) := by
  let M := multipleC H a w z p L 1 1 11 d (n+i)
  let g := LinearMap.mulLeft k H
  let Q₁ := physical k (a-10) (i-5) (i-5) d (n+i-altitude d H)
  let Q₂ := physical k (a-10) (i-5) (i-5) d (n-altitude d H)
  have hm : V ≤ M := fun F hF => factor_physicalC (.inl ht) (.inl hr) (.inl hs)
    (room_le (hv hF)) (hV F hF)
  have hm' : Q₁.map g ≤ M := by
    change Q₁.map g ≤ (stock k (a-H.totalDegree) (w-Raw.index H) (z-1) (p-1) (L-11) d
      (n+i-altitude d H)).map g
    rw [hb,hu]
    exact Submodule.map_mono (small_in (by omega) (by omega) (by omega) (by omega))
  have hcap : V ⊓ Q₁.map g ≤ Q₂.map g := by
    intro F hF
    obtain ⟨hF,Q,hQ,rfl⟩ := (show F ∈ V ∧ F ∈ Q₁.map g from hF)
    exact ⟨Q,low_multiple hH hu hi hQ (hv hF),rfl⟩
  have hg : Function.Injective g := fun _ _ he => mul_left_cancel₀ hH he
  rw [← physical_dim k,← physical_dim k]
  change finrank k V + finrank k Q₁ ≤ _ + finrank k Q₂
  rw [(Submodule.equivMapOfInjective g hg Q₁).finrank_eq,
      ←Submodule.finrank_sup_add_finrank_inf_eq]
  refine Nat.add_le_add ?_ ((Submodule.finrank_mono hcap).trans (Submodule.finrank_map_le ..))
  refine (Submodule.finrank_mono (sup_le hm hm')).trans ?_
  unfold M
  have hs' := multiple_dimC H a w z p L 1 1 11 d (n+i)
  rwa [hb,hu] at hs'

variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} [Fintype ι] [CharP k 2130706433]

def gain (a w z p L n i j δ : ℕ) :=
  262144*δ + i*Biv.sizeBox a (i-1) +
    volume (a-10) (w-4) (z-1) (p-1) (L-11) 131071 (n+i-j) +
    Contact.columns (a-10) (i-5) (i-5) 131071 (n-j) <
    volume a w z p L 131071 (n+i) +
    Contact.columns (a-10) (i-5) (i-5) 131071 (n+i-j)

theorem choose_section (hh : Raw.Atom R H) (hb : H.totalDegree=10) (hu : Raw.index H=4)
    (ht : Clipped.endWeight H=1) (hr : topPair H=1) (hs : topSlope H=11)
    (hi : 5 ≤ i) (hw : i ≤ w) (hz : i ≤ 3*z) (hp : i ≤ 2*p)
    (hL : a+i+11 ≤ L) (hn : altitude 131071 H ≤ n) (hd : 131071*a ≤ n)
    (h₀ : volume a w z p L 131071 (n+i) ≤ 262144*δ +
      finrank k (reserveC pin msg μ H a w z p L 131071 (n+i)))
    (hg : gain a w z p L n i (altitude 131071 H) δ) :
    ∃ F ∈ room k a w z p L 131071 n i,¬ H ∣ F ∧ congruent pin msg μ H F := by
  let V := room k a w z p L 131071 n i
  let W := reserveC pin msg μ H a w z p L 131071 (n+i)
  have hW : W ⊔ V ≤ stock k a w z p L 131071 (n+i) := sup_le reserve_leC room_le
  have hd' := Submodule.finrank_mono hW
  rw [stock_dim] at hd'
  by_contra! h
  have ht' := defect hh.prime.ne_zero hb hu ht hr hs hi hw hz hp hL hn (W ⊓ V) inf_le_right
    (fun F hF => by_contra fun hf => h F hF.2 hf (in_reserveC.mp hF.1).2)
  have hc := room_dim (i:=i) (w:=w) (z:=z) (p:=p) (L:=L) k hd
  have hx := Submodule.finrank_sup_add_finrank_inf_eq W V
  change _ ≤ finrank k V + _ at hc
  change _ ≤ _ + finrank k W at h₀
  unfold gain at hg
  omega

open Scalar7109.Window
def reduced (a w z p L n i j δ : ℕ) :=
  262144*δ + i*Biv.sizeBox a (i-1) +
    volume (a-10) (w-4) (z-1) (p-1) (L-11) 131071 (n+i-j) <
  volume a w z p L 131071 (n+i) + i*Biv.sizeBox (a-10) (i-5)

theorem reduced.gain (h : reduced a w z p L n i j δ) (hn : j ≤ n)
    (hd : 131071*(a-10) ≤ n-j) : gain a w z p L n i j δ := by
  have h₀ := Biv.linear_exact hd (i-5)
  have h₁ := Biv.linear_exact (hd.trans (show n-j≤n+i-j by omega)) (i-5)
  rw [show n+i-j=n-j+i by omega,add_mul] at h₁
  unfold reduced at h
  unfold Extra.gain
  rw [show n+i-j=n-j+i by omega] at h ⊢
  omega

open Swell
def valid (a w z p L n i j δ : ℕ) :=
  Four.shapeTest a w z p L && Four.shapeTest (a-10) (w-4) (z-1) (p-1) (L-11) &&
  decide (i-1≤a ∧ i-5≤a-10 ∧ 131071*a≤n+i ∧ 131071*(a-10)≤n+i-j ∧
    262144*δ + i*Biv.massFast a (i-1) +
      (n+i-j)*valueCount (a-10) (w-4) (z-1) (p-1) (L-11) +
      131071*valueDegree a w z p L <
      (n+i)*valueCount a w z p L +
      i*Biv.massFast (a-10) (i-5) +
      131071*valueDegree (a-10) (w-4) (z-1) (p-1) (L-11))

theorem valid_sound (h : valid a w z p L n i j δ=true) : reduced a w z p L n i j δ := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hg⟩,ha,hb,hc,hd,h⟩ := h
  have h₁ := Four.columns hc hf
  have h₂ := Four.columns hd hg
  rw [reduced,Biv.mass_fast ha,Biv.mass_fast hb]
  omega



def success (a w z p y m e i l h δ : ℕ) :=
  decide (a≤170000 ∧ w≤73500 ∧ 5 ≤ i ∧ i≤w ∧ i≤3*z ∧ i≤2*p ∧ a+i+11≤a+w-y ∧
    (131071≤178344 ∧ e*(h+178344-131071)+h≤m*178344) ∧
    131071*a ≤ limitAt 131071 h m e ∧ 131071*(a-10) ≤ limitAt 131071 h m e-h) &&
  Four.meter a w z p y 11 1 m e δ 0 &&
  valid a w z p (a+w-y) (limitAt 131071 l m e) i l δ &&
  valid a w z p (a+w-y) (limitAt 131071 h m e) i h δ

def certify (j : ℕ) := ∃ a w z p y m e i δ,
  a≤170000 ∧ w≤73500 ∧ 5 ≤ i ∧ i≤w ∧ i≤3*z ∧ i≤2*p ∧ a+i+11≤a+w-y ∧
  j≤limitAt 131071 j m e ∧ 131071*a≤limitAt 131071 j m e ∧
  Four.meter a w z p y 11 1 m e δ 0 = true ∧
  gain a w z p (a+w-y) (limitAt 131071 j m e) i j δ

variable {y : ℕ}
theorem success_sound (hs : success a w z p y m e i l h δ=true)
    (hl : l≤j) (hh : j≤h) : certify j := by
  simp only [success,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨ha,hw,hi,h₁,h₂,h₃,h₄,h₅,hd,hd'⟩,hm⟩,hlow⟩,hhigh⟩ := hs
  change allowed 131071 h m e at h₅
  have ht {k : ℕ} (hk : k≤h) : limitAt 131071 h m e ≤ limitAt 131071 k m e :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _
  refine ⟨a,w,z,p,y,m,e,i,δ,ha,hw,hi,h₁,h₂,h₃,h₄,(h₅.mono hh).limit,hd.trans (ht hh),hm,?_⟩
  apply reduced.gain _ (h₅.mono hh).limit
    (hd'.trans (by have := ht hh;omega))
  obtain ⟨P,Q,hpos,hg⟩ := weights hl hh
  have hv := (hg.limits (OnLine.fixed P Q 131071) (h₅.mono (hl.trans hh)) (h₅.mono hh) h₅).add
    (OnLine.fixed _ _ i)
  have hx : ∀ k≤h,k ≤ limitAt 131071 k m e + i := fun k hk => (h₅.mono hk).limit.trans (Nat.le_add_right ..)
  have he := hv.sub hg (hx _ (hl.trans hh)) (hx _ hh) (hx _ le_rfl)
  have hr := (OnLine.fixed P Q (262144*δ+i*Biv.sizeBox a (i-1))).below.add
    (he.pairHi (a-10) (w-4) (z-1) (p-1) (a+w-y-11) 131071)
  have hT (k : ℕ) (hk : k≤h) : 131071*a≤limitAt 131071 k m e+i := (hd.trans (ht hk)).trans (Nat.le_add_right ..)
  exact hr.strict ((hv.pairEq (w:=w) z p (a+w-y) (hT _ (hl.trans hh)) (hT _ hh) (hT _ le_rfl)).add
    (OnLine.fixed P Q (i*Biv.sizeBox (a-10) (i-5)))) hpos (valid_sound hlow) (valid_sound hhigh)

set_option maxHeartbeats 20000000 in
theorem test11 (hl : 1310710≤j) (hh : j<1311600) : certify j := by
  by_cases hx : j ≤ 1310890
  · exact success_sound (a:=164872) (w:=73453) (z:=20335) (p:=34372) (y:=25797) (m:=154854) (e:=4423) (i:=41700) (l:=1310710) (h:=1310890) (δ:=13586041973650910174) (by decide +kernel) (by omega) (by omega)
  · exact success_sound (a:=164489) (w:=73265) (z:=20197) (p:=34230) (y:=25667) (m:=154515) (e:=4413) (i:=41700) (l:=1310891) (h:=1311600) (δ:=13450853132281094251) (by decide +kernel) (by omega) (by omega)


open Four
theorem reserve_bound (hh : Raw.Atom R H)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hf : H ∈ frame k 10 4 1 r l)
    (hm : Four.meter a w z p y l r m e δ 0=true) (q : ℕ) :
    volume a w z p (a+w-y) 131071 q ≤ 262144*δ +
      finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z p (a+w-y) 131071 q) := by
    let col₁ i := column w (z-1) (m-e*μ i) (μ i)
    let col₂ i := column w (p-r) (m-e*μ i) (μ i)
    let col₃ i := Four.height a w z p y r (m-e*μ i) (μ i)-l
    let g (i : ι) := modTestC H (pin i) (msg i) (a-10) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
    let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
      (a-10) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
    let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
    let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
    let S := stock k a w z p (a+w-y) 131071 q
    have ha := simultaneous (V:=stock k a w z p (a+w-y) 131071 q)
      (W:=reserveC pin msg (fun i => m-e*μ i) H a w z p (a+w-y) 131071 q) (P:=T) g (by
        intro F hF ha
        refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
        obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (ha i)
        exact ⟨G,hg⟩)
    rw [stock_dim] at ha
    refine ha.trans (Nat.add_le_add_right ?_ _)
    have hlocal : (∑ i,finrank k (S.map (g i))) + (∑ i,(8-μ i))*0 ≤ 262144*δ := by
      rw [sum_mul,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
      refine sum_le_sum fun i _ => local_fee hf hu hm (hp i) ?_ 131071 q
      have := contact_bound hh (hp i).divides
      omega
    change (∑ i,finrank k (S.map (g i))) ≤ 262144*δ
    omega

theorem vanishes {P : Polynomial k} {J : Finset ι}
    (hi : Function.Injective pin) (hp : P.natDegree ≤ 131071)
    (hits : ∀ i ∈ J,P.eval (pin i) = msg i) (hc : J.card=178344)
    (hh : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hF : congruent pin msg (fun i => m-e*μ i) H F)
    (hz : eval (state P) H = 0) (hs : eval (state P) (pderiv 3 H) ≠ 0)
    (hV : F ∈ room k a w z p L 131071 (limitAt 131071 (altitude 131071 H) m e) i)
    (hn : 0 < limitAt 131071 (altitude 131071 H) m e) :
    eval (state P) F = 0 := by
  have he := regular_sum hi hp hits hh hs
  rw [hc] at he
  have hw := Nat.mul_le_mul_left e
    (show ∑ i ∈ J,μ i ≤ altitude 131071 H+178344-131071 by omega)
  have hx := sum_shortfall J μ e m
  rw [hc] at hx
  have ht := evaluate hp (by decide) hV hn
  by_contra hne
  have hb : ∑ j ∈ J,(m-e*μ j) ≤ (eval (state P) F).natDegree := by
    refine roots_bound hi hne ?_
    intro j hj
    obtain ⟨G,hG⟩ := hF j
    have hh := read_order (hits j hj) hG
    rwa [map_sub,map_mul,hz,zero_mul,sub_zero] at hh
  unfold limitAt at ht
  omega
end Aster71.Bevel.Extra
end

open Aster71
section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Scalar7109.Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Aster71.Bevel Aster71.Bevel.Flat


open Aster71.Bevel.Extra
theorem slope_twelve (g : Source ρ fam R E) (h : Rich fam jets R H 19900000000000000)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hd : Fits fam 131071) :
    Aster71.DoubleCut.topPair H = 1 ∧ topSlope H = 12 ∧ altitude 131071 H < 1382450 := by
  obtain ⟨hr,h₀⟩ := slope_gap g h hb hu hd
  rcases h₀ with ⟨hs,hl⟩|hx
  · have hi := altitude_degree 131071 h.prime.ne_zero
    rw [hb] at hi
    obtain ⟨a,w,zCap,P,y,m,e,i,δ,ha,hw,hi₁,hi₂,hi₃,hi₄,hi₅,hn,hn',hm,hg⟩ :=
      test11 (by omega) hl
    have hd' : pderiv 3 H ≠ 0 := by
      intro hzero
      apply h.full.derivative
      rw [pderiv_map,hzero,map_zero]
    have ht : Aster71.Clipped.endWeight H = 1 := by
      have he := Four.cap_four hu
      have hh : Aster71.Clipped.endWeight H ≠ 0 := by
        rw [Aster71.Clipped.endWeight_eq]
        exact fun hh => hd' (pderiv_eq_zero_of_degreeOf_eq_zero hh)
      omega
    choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
    have ha₀ : Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩
    have hprec : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
      fun i => ⟨(hμ i).divides,(hμ i).next⟩
    have hf : H ∈ Aster71.Bevel.frame k 10 4 1 1 11 :=
      Aster71.Bevel.joint_box.mpr ⟨hb.le,hu.le,ht.le,hr.le,hs.le⟩
    obtain ⟨F,hF,hne,he⟩ := choose_section ha₀ hb hu ht hr hs hi₁ hi₂ hi₃ hi₄ hi₅ hn hn'
      (Extra.reserve_bound ha₀ hprec IRSProfile.card_index hb hu hf hm _) hg
    exfalso
    have hbox := phys_le (stock_full (room_le hF))
    refine (show ¬ 19900000000000000 < 18730000000000000 by decide)
      (regular_graph h g hb hu ha hw hbox hne ?_)
    intro z hz h₁ h₂
    obtain ⟨s,hc,hh⟩ := chosen ρ fam hz
    exact vanishes (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
      hh hc hprec he h₁ h₂ hF ((show 0 < 131071*10 by decide).trans_le (hi.trans hn))
  exact ⟨hr,hx⟩

end Scalar7109.Contact
end
end
end ScalarBonus

section ScalarPlane
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Scalar7109.Plane
open Polynomial Finset Matrix
open scoped Classical
variable {k : Type} [Field k] {m n i j l d U V u v q : ℕ}
local notation "R₀" => Polynomial k
local notation "B₀" => Polynomial (Polynomial k)
variable {f g : Polynomial (Polynomial k)} {t : Polynomial k}

def high (d U : ℕ) (f : B₀) :=
  ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + d*i ≤ U

theorem degree_cap (hf : high d U f) (hg : high d V g)
    (ht : n*U+m*V ≤ l+d*(m*n)) : (Polynomial.resultant f g m n).natDegree ≤ l := by
  rw [Polynomial.resultant,Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def,zsmul_eq_mul]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [show ((σ.sign.val : ℤ) : R₀).natDegree = 0 from by
    rw [← map_intCast (Polynomial.C (R:=k))];exact natDegree_C _,zero_add]
  let M := sylvester f g m n
  by_cases hh : ∏ i,M (σ i) i = 0
  · change (∏ i,M (σ i) i).natDegree ≤ l
    rw [hh,natDegree_zero];omega
  have ha (i) : M (σ i) i ≠ 0 := (Finset.prod_ne_zero_iff.mp hh) _ (mem_univ _)
  have h₀ (i : Fin m) : (M (σ (Fin.castAdd n i)) (Fin.castAdd n i)).natDegree
      + d*(σ (Fin.castAdd n i)).val ≤ V+d*i.val := by
    have hx := ha (Fin.castAdd n i)
    rw [show M=sylvester f g m n from rfl,sylvester,Matrix.of_apply,Fin.addCases_left] at hx ⊢
    split at hx
    next h =>
      rw [if_pos h]
      have he := hg _ hx
      rw [Nat.mul_sub] at he
      have := Nat.mul_le_mul_left d h.1
      omega
    exact False.elim (hx rfl)
  have h₁ (i : Fin n) : (M (σ (Fin.natAdd m i)) (Fin.natAdd m i)).natDegree
      + d*(σ (Fin.natAdd m i)).val ≤ U+d*i.val := by
    have hx := ha (Fin.natAdd m i)
    rw [show M=sylvester f g m n from rfl,sylvester,Matrix.of_apply,Fin.addCases_right] at hx ⊢
    split at hx
    next h =>
      rw [if_pos h]
      have he := hf _ hx
      rw [Nat.mul_sub] at he
      have := Nat.mul_le_mul_left d h.1
      omega
    exact False.elim (hx rfl)
  have h₂ : (∑ i,((M (σ i) i).natDegree+d*(σ i).val)) ≤
      (∑ i : Fin m,(V+d*i.val))+(∑ i : Fin n,(U+d*i.val)) := by
    rw [Fin.sum_univ_add]
    exact Nat.add_le_add (sum_le_sum fun i _ => h₀ i) (sum_le_sum fun i _ => h₁ i)
  rw [sum_add_distrib,Equiv.sum_comp σ (fun i => d*i.val),Fin.sum_univ_add (fun i => d*i.val)] at h₂
  simp only [Fin.val_castAdd,Fin.val_natAdd,Nat.mul_add,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul] at h₂
  rw [show n*(d*m)=d*(m*n) by ring] at h₂
  refine (natDegree_prod_le univ (fun i => M (σ i) i)).trans ?_
  omega

def vanish (t : R₀) (q : ℕ) (f : B₀) := ∀ h : ℕ, t^(q-h) ∣ f.coeff h

/-- Column weights and row weights give a lower bound on determinant multiplicity. -/
theorem det_budget (M : Matrix (Fin n) (Fin n) R₀) (a b : Fin n → ℕ)
    (hm : ∀ i j,t^(a j-b i) ∣ M i j)
    (ht : l + ∑ i,b i ≤ ∑ i,a i) : t^l ∣ M.det := by
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def,zsmul_eq_mul]
  apply dvd_mul_of_dvd_right
  have h := Finset.prod_dvd_prod_of_dvd (s:=univ) (fun i => t^(a i-b (σ i)))
    (fun i => M (σ i) i) (fun i _ => hm _ _)
  rw [Finset.prod_pow_eq_pow_sum] at h
  refine (pow_dvd_pow _ ?_).trans h
  have hm' : ∑ i,a i ≤ ∑ i,(a i-b (σ i)+b (σ i)) :=
    sum_le_sum fun _ _ => by omega
  rw [sum_add_distrib,Equiv.sum_comp σ b] at hm'
  omega

def changeBlock (t : R₀) (f g : B₀) (n h : ℕ) : Matrix (Fin (n+1+n)) (Fin (n+1+n)) R₀ :=
  let M := sylvester f g (n+1) n
  Matrix.of fun i j => if n+1≤j.val ∧ j.val<n+1+h then
      t*M i j + M i ⟨j.val-n,by omega⟩ else M i j

theorem det_changeBlock (h : u≤n) :
    (changeBlock t f g n u).det=t^u*Polynomial.resultant f g (n+1) n := by
  induction u with
  | zero =>
    have h₀ : changeBlock t f g n 0=sylvester f g (n+1) n := by
      apply Matrix.ext; intro i j
      simp [changeBlock]
    rw [h₀,pow_zero,one_mul];rfl
  | succ u ih =>
    let A := changeBlock t f g n u
    let c : Fin (n+1+n) := ⟨n+1+u,by omega⟩
    let r : Fin (n+1+n) := ⟨u+1,by omega⟩
    have he : changeBlock t f g n (u+1) = A.updateCol c
        (t • (fun i => A i c) + (fun i => A i r)) := by
      apply Matrix.ext; intro i j
      rw [Matrix.updateCol_apply]
      split
      next h =>
        subst j
        simp only [A,c,r,changeBlock,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        simp [show n+1+u-n=u+1 by omega,show ¬n+1≤u+1 by omega]
      next hn =>
        have h' : j.val ≠ n+1+u := fun h => hn (Fin.ext h)
        simp only [A,changeBlock,Matrix.of_apply]
        simp only [show (n+1≤j.val ∧ j.val<n+1+(u+1)) ↔ (n+1≤j.val ∧ j.val<n+1+u) by omega]
    have hrc : r ≠ c := fun h => by have hh := congrArg Fin.val h;dsimp [c,r] at hh;omega
    rw [he,Matrix.det_updateCol_add,Matrix.det_updateCol_smul,Matrix.updateCol_eq_self,
      Matrix.det_updateCol_eq_zero hrc,add_zero,pow_succ',mul_assoc,←ih (by omega)]

theorem block_left (i : Fin (n+1+n)) (j : Fin (n+1)) (hg : g.natDegree≤n) :
    changeBlock t f g n u i (Fin.castAdd n j) =
    if j.val ≤ i.val then g.coeff (i.val-j.val) else 0 := by
  simp only [changeBlock,Matrix.of_apply,Fin.val_castAdd,show ¬n+1≤j.val by omega,false_and,if_false,
    sylvester,Fin.addCases_left,Set.mem_Icc]
  split_ifs <;> first | rfl | exact coeff_eq_zero_of_natDegree_lt (by omega) |
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm | omega

theorem block_right (i : Fin (n+1+n)) (j : Fin n) (hf : f.natDegree≤n+1) (hg : g.natDegree≤n) :
    changeBlock t f g n u i (Fin.natAdd (n+1) j) =
    if j.val ≤ i.val then
      if j.val<u then (C t*f+Polynomial.X*g).coeff (i.val-j.val) else f.coeff (i.val-j.val)
    else 0 := by
  let M := sylvester f g (n+1) n
  have hr : M i (Fin.natAdd (n+1) j) =
      if j.val ≤ i.val then f.coeff (i.val-j.val) else 0 := by
    simp only [M,sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc]
    split_ifs <;> first | rfl | exact coeff_eq_zero_of_natDegree_lt (by omega) |
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm | omega
  have hl : M i (Fin.castAdd n j.succ) =
      if j.val+1 ≤ i.val then g.coeff (i.val-(j.val+1)) else 0 := by
    simp only [M,sylvester,Matrix.of_apply,Fin.addCases_left,Fin.val_succ,Set.mem_Icc]
    split_ifs <;> first | rfl | exact coeff_eq_zero_of_natDegree_lt (by omega) |
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm | omega
  have he : (⟨(Fin.natAdd (n+1) j).val-n,by rw [Fin.val_natAdd];omega⟩ : Fin (n+1+n)) =
      Fin.castAdd n j.succ := by ext; simp only [Fin.val_natAdd,Fin.val_castAdd,Fin.val_succ];omega
  rw [changeBlock,Matrix.of_apply,he]
  simp only [M] at hl hr
  rw [hl,hr,Fin.val_natAdd,coeff_add,coeff_C_mul]
  by_cases h : j.val+1 ≤ i.val
  · rw [if_pos h,if_pos (show j.val ≤ i.val by omega),
      show i.val-j.val=i.val-(j.val+1)+1 by omega,coeff_X_mul]
    split_ifs <;> first | rfl | omega
  rw [if_neg h,show i.val-j.val=0 by omega,coeff_X_mul_zero]
  split_ifs <;> first | rfl | omega | simp

def charge (q : ℕ) := q*q+q-1
def weight (n q : ℕ) (j : Fin (n+1+n)) := Fin.addCases (motive:=fun _ : Fin (n+1+n) => ℕ)
  (fun h : Fin (n+1) => min (2*q) (q+h.val))
  (fun h : Fin n => min (2*q) (q+h.val+(if h.val<q-1 then 2 else 0))) j

private theorem accounting (hn : n≤8) (hq : q≤n+1) :
    q-1 + charge q + (∑ i : Fin (n+1+n),min (2*q) i.val) ≤ ∑ i,weight n q i := by
  rw [Fin.sum_univ_add (weight n q)]
  simp only [weight,Fin.addCases_left,Fin.addCases_right]
  rw [Fin.sum_univ_eq_sum_range (fun i => min (2*q) i),
      Fin.sum_univ_eq_sum_range (fun i => min (2*q) (q+i)),
      Fin.sum_univ_eq_sum_range (fun i => min (2*q) (q+i+(if i<q-1 then 2 else 0)))]
  have check : ∀ n : Fin 9,∀ q : Fin 10,q.val≤n.val+1 →
      q.val-1 + charge q.val + (∑ i ∈ range (n.val+1+n.val),min (2*q.val) i) ≤
      (∑ i ∈ range (n.val+1),min (2*q.val) (q.val+i))+
      ∑ i ∈ range n.val,min (2*q.val) (q.val+i+(if i<q.val-1 then 2 else 0)) := by decide +kernel
  exact check ⟨n,by omega⟩ ⟨q,by omega⟩ hq

theorem local_bound (hn : n≤8) (hq : q≤n+1) (ht : t≠0)
    (hf : f.natDegree≤n+1) (hg : g.natDegree≤n)
    (ha : vanish t q f) (hb : vanish t q g) (hc : vanish t (q+2) (C t*f+Polynomial.X*g)) :
    t^charge q ∣ resultant f g (n+1) n := by
  have h₀ : t^(q-1 + charge q) ∣ (changeBlock t f g n (q-1)).det := by
    refine det_budget _ (weight n q) (fun i => min (2*q) i.val) ?_ (accounting hn hq)
    intro i j
    induction j using Fin.addCases with
    | left j =>
      rw [block_left i j hg,weight,Fin.addCases_left]
      split
      · exact (pow_dvd_pow t (by omega)).trans (hb _)
      exact dvd_zero _
    | right j =>
      rw [block_right i j hf hg,weight,Fin.addCases_right]
      by_cases h : j.val ≤ i.val
      · rw [if_pos h]
        split
        · refine (pow_dvd_pow t ?_).trans (hc (i.val-j.val))
          omega
        refine (pow_dvd_pow t ?_).trans (ha (i.val-j.val))
        omega
      rw [if_neg h];exact dvd_zero _
  rw [det_changeBlock (n:=n) (u:=q-1) (by omega),pow_add] at h₀
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ ht)).mp h₀

def apart (f g : B₀) : Prop :=
  ∀ P : B₀, Prime P → P.natDegree ≠ 0 → P ∣ f → ¬ P ∣ g

local notation "φ" => algebraMap (Polynomial k) (FractionRing (Polynomial k))

theorem lift_coprime (hg : g≠0) (h : apart f g) :
    IsCoprime (f.map φ) (g.map φ) := by
  have hi := IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))
  have main (a b : B₀) (ha : a≠0) (hh : apart a b) :
      IsCoprime (a.map φ) (b.map φ) := by
    induction a using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (ha rfl).elim
    | h₂ a hu =>
      have hu' : IsUnit (a.map φ) := hu.map (Polynomial.mapRingHom φ)
      obtain ⟨x,hx⟩ := hu'.exists_left_inv
      exact ⟨x,0,by rw [zero_mul,add_zero,hx]⟩
    | h₃ a P ha₀ hp ih =>
      rw [Polynomial.map_mul]
      apply IsCoprime.mul_left _ (ih ha₀ (fun Q hQ hq hd => hh Q hQ hq (dvd_mul_of_dvd_right hd _)))
      by_cases hn : P.natDegree = 0
      · have hu : IsUnit (P.map φ) := by
          apply Polynomial.isUnit_iff_degree_eq_zero.mpr
          rw [degree_eq_natDegree ((Polynomial.map_ne_zero_iff hi).mpr hp.ne_zero),
            natDegree_map_eq_of_injective hi, hn]
          rfl
        obtain ⟨x,hx⟩ := hu.exists_left_inv
        exact ⟨x,0,by rw [zero_mul,add_zero,hx]⟩
      have hm := hp.irreducible.isPrimitive hn
      have hr := (hm.irreducible_iff_irreducible_map_fraction_map (K:=FractionRing (Polynomial k))).mp
        hp.irreducible
      exact hr.coprime_iff_not_dvd.mpr (fun hd =>
        hh P hp hn (dvd_mul_right ..) (hm.dvd_of_fraction_map_dvd_fraction_map hd))
  exact (main g f hg (fun P hp hn hd he => h P hp hn he hd)).symm

theorem det_ne (hg : g≠0) (h : apart f g) : resultant f g ≠ 0 := by
  have hi := IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))
  have he := Polynomial.resultant_ne_zero _ _ (lift_coprime hg h)
  rw [natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,
    resultant_map_map] at he
  exact fun hzero => he (by rw [hzero,map_zero])

theorem det_shift (hf : f.natDegree≤m) (hg : g.natDegree≤n)
    (hh : f.natDegree=m ∨ g.natDegree=n) (z : R₀) :
    resultant (taylor z f) (taylor z g) m n = resultant f g m n := by
  have ht := resultant_taylor f g z
  rw [natDegree_taylor,natDegree_taylor] at ht
  rcases hh with rfl|rfl
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hg
    rw [resultant_add_right_deg _ _ _ _ _ (by rw [natDegree_taylor]),
      resultant_add_right_deg _ _ _ _ _ le_rfl,ht,coeff_taylor_natDegree,coeff_natDegree]
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hf
  rw [resultant_add_left_deg _ _ _ _ _ (by rw [natDegree_taylor]),
    resultant_add_left_deg _ _ _ _ _ le_rfl,ht,coeff_taylor_natDegree,coeff_natDegree]

theorem padded_ne (hm : 0<m) (hg : g≠0) (h : apart f g) (hf : f.natDegree≤m) (hn : g.natDegree≤n)
    (hh : f.natDegree=m ∨ g.natDegree=n) : resultant f g m n ≠ 0 := by
  rcases hh with rfl|rfl
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [resultant_add_right_deg _ _ _ _ _ le_rfl,coeff_natDegree]
    have ha : f≠0 := by intro he;rw [he,natDegree_zero] at hm;omega
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr ha)) (det_ne hg h)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hf
  rw [resultant_add_left_deg _ _ _ _ _ le_rfl,coeff_natDegree]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp))
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg))) (det_ne hg h)

open Aster71.Contact

def Angular (α β : k) (j : ℕ) (f g : B₀) :=
  let a := taylor (C β) f
  let b := taylor (C β) g
  vanish (localX α) (j-2) a ∧ vanish (localX α) (j-2) b ∧
    vanish (localX α) j (C (localX α)*a + Polynomial.X*b)

theorem vertical (z : R₀) (hf : vanish t q (taylor z f)) (hq : f.natDegree < q) : C t ∣ f := by
  have h : C t ∣ taylor z f := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro i
    by_cases hn : i<f.natDegree+1
    · exact (dvd_pow_self t (by omega : q-i ≠ 0)).trans (hf i)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];omega)]
    exact dvd_zero _
  obtain ⟨P,hP⟩ := h
  have he := congrArg (taylor (-z)) hP
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at he
  exact ⟨_,he⟩

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem simple_budget (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hn : g≠0) (hr : apart f g)
    (hv : ∀ i, ¬ (C (localX (pin i)) ∣ f ∧ C (localX (pin i)) ∣ g))
    (hf : high 131071 (9*131071+v) f) (hg : high 131071 (8*131071+v) g)
    (hd : f.natDegree ≤ 9) (he : g.natDegree ≤ 8)
    (hp : ∀ i, Angular (pin i) (msg i) (μ i) f g) :
    1310792 ≤ 12*(∑ i,(8-μ i))+17*v := by
  let n := max g.natDegree (f.natDegree-1)
  have hn₁ : n≤8 := by unfold n;omega
  have hm : f.natDegree≤n+1 := by unfold n;omega
  have hg' : g.natDegree≤n := le_max_left _ _
  have hh : f.natDegree=n+1 ∨ g.natDegree=n := by unfold n;omega
  let D := resultant f g (n+1) n
  have hz : D≠0 := padded_ne (by omega) hn hr hm hg' hh
  have hd' : D.natDegree ≤ 72*131071 + 17*v := by
    apply degree_cap hf hg
    have : n*v ≤ 8*v := Nat.mul_le_mul_right _ hn₁
    interval_cases n <;> nlinarith
  let c := fun i => charge (μ i-2)
  have hlocal (i : ι) : localX (pin i)^c i ∣ D := by
    obtain ⟨ha,hb,hc⟩ := hp i
    have hk : μ i-2 ≤ n+1 := by
      by_contra! hh
      exact hv i ⟨vertical _ ha (by omega),vertical _ hb (by omega)⟩
    by_cases h : 2≤μ i
    · unfold D c
      rw [← det_shift hm hg' hh (C (msg i))]
      rw [← Nat.sub_add_cancel h] at hc
      apply local_bound hn₁ hk (X_sub_C_ne_zero _)
        (by rw [natDegree_taylor];exact hm) (by rw [natDegree_taylor];exact hg') ha hb hc
    rw [show c i=0 from by unfold c charge;rw [show μ i-2=0 by omega],pow_zero]
    exact one_dvd _
  have htotal : ∑ i,c i ≤ 72*131071+17*v :=
    (roots_bound (J:=univ) (μ:=c) hi hz (fun i _ => hlocal i)).trans hd'
  have hnum : 262144*41 ≤ (∑ i,c i)+12*(∑ i,(8-μ i)) := by
    rw [mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun i _ => ?_
    unfold c charge
    have h : μ i-2 ≤ n+1 := by
      obtain ⟨ha,hb,hc⟩ := hp i
      by_contra! hh
      exact hv i ⟨vertical _ ha (by omega),vertical _ hb (by omega)⟩
    generalize μ i = j at *
    have : j≤11 := by omega
    interval_cases j <;> decide
  omega

end Scalar7109.Plane
end
end ScalarPlane

section ScalarDrift
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Scalar7109.Plane
open Polynomial Finset Matrix
open scoped Classical
variable {k : Type} [Field k] {m n i j l d U V u v q : ℕ}
local notation "R₀" => Polynomial k
local notation "B₀" => Polynomial (Polynomial k)
variable {f g : Polynomial (Polynomial k)} {t : Polynomial k}


open Aster71.Contact
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem constant_of_apart (hh : apart f 0) : f.natDegree=0 := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ p h =>
    obtain ⟨a,_,rfl⟩ := Polynomial.isUnit_iff.mp h
    exact natDegree_C _
  | h₃ a P ha hp ih =>
    have hn : P.natDegree=0 := by
      by_contra h
      exact hh P hp h (dvd_mul_right ..) (dvd_zero _)
    rw [natDegree_mul hp.ne_zero ha,hn,zero_add]
    exact ih (fun Q hQ hq hd => hh Q hQ hq (dvd_mul_of_dvd_right hd _))
theorem reduced_budget (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hl : l≤131071) (hr : apart f g)
    (hv : ∀ i, ¬ (C (localX (pin i)) ∣ f ∧ C (localX (pin i)) ∣ g))
    (hf : high 131071 (9*131071+v-l) f) (hg : high 131071 (8*131071+v-l) g)
    (hd : f.natDegree ≤ 9) (he : g.natDegree ≤ 8)
    (hp : ∀ i, Angular (pin i) (msg i) (μ i) f g) :
    1310792+12*l ≤ 12*(∑ i,(8-μ i))+17*v := by
  by_cases hn : g=0
  · subst g
    have hd' := constant_of_apart hr
    have hx : 262144*6 ≤ ∑ i,(8-μ i) := by
      rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
      refine sum_le_sum fun i _ => ?_
      have hj : μ i ≤ 2 := by
        by_contra! h
        exact hv i ⟨vertical _ (hp i).1 (by omega),dvd_zero _⟩
      omega
    omega
  let n := max g.natDegree (f.natDegree-1)
  have hn₁ : n≤8 := by unfold n;omega
  have hm : f.natDegree≤n+1 := by unfold n;omega
  have hg' : g.natDegree≤n := le_max_left _ _
  have hh : f.natDegree=n+1 ∨ g.natDegree=n := by unfold n;omega
  let D := resultant f g (n+1) n
  have hz : D≠0 := padded_ne (by omega) hn hr hm hg' hh
  have hd' : D.natDegree ≤ 72*131071 + 17*v-12*l := by
    apply degree_cap hf hg

    interval_cases n <;> omega
  let c := fun i => charge (μ i-2)
  have hlocal (i : ι) : localX (pin i)^c i ∣ D := by
    obtain ⟨ha,hb,hc⟩ := hp i
    have hk : μ i-2 ≤ n+1 := by
      by_contra! hh
      exact hv i ⟨vertical _ ha (by omega),vertical _ hb (by omega)⟩
    by_cases h : 2≤μ i
    · unfold D c
      rw [← det_shift hm hg' hh (C (msg i))]
      rw [← Nat.sub_add_cancel h] at hc
      apply local_bound hn₁ hk (X_sub_C_ne_zero _)
        (by rw [natDegree_taylor];exact hm) (by rw [natDegree_taylor];exact hg') ha hb hc
    rw [show c i=0 from by unfold c charge;rw [show μ i-2=0 by omega],pow_zero]
    exact one_dvd _
  have htotal : ∑ i,c i ≤ 72*131071+17*v-12*l :=
    (roots_bound (J:=univ) (μ:=c) hi hz (fun i _ => hlocal i)).trans hd'
  have hnum : 262144*41 ≤ (∑ i,c i)+12*(∑ i,(8-μ i)) := by
    rw [mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun i _ => ?_
    unfold c charge
    have h : μ i-2 ≤ n+1 := by
      obtain ⟨ha,hb,hc⟩ := hp i
      by_contra! hh
      exact hv i ⟨vertical _ ha (by omega),vertical _ hb (by omega)⟩
    generalize μ i = j at *
    have : j≤11 := by omega
    interval_cases j <;> decide
  omega


theorem divide_high (h : high d U (C t*f)) (ht : t≠0) : high d (U-t.natDegree) f := by
  intro i hi
  have hh := h i (by rw [coeff_C_mul];exact mul_ne_zero ht hi)
  rw [coeff_C_mul,natDegree_mul ht hi] at hh
  omega

theorem drop_order (α : k) (ht : t≠0) (h : vanish (localX α) j (C t*f)) :
    vanish (localX α) (j-rootMultiplicity α t) f := by
  intro i
  by_cases hi : f.coeff i = 0
  · rw [hi];exact dvd_zero _
  have hh := h i
  rw [coeff_C_mul] at hh
  have hn := mul_ne_zero ht hi
  have hx := (le_rootMultiplicity_iff hn).mpr hh
  rw [rootMultiplicity_mul hn] at hx
  exact (le_rootMultiplicity_iff hi).mp (by omega)

theorem divide_angular {α β : k} (ht : t≠0) (h : Angular α β j (C t*f) (C t*g)) :
    Angular α β (j-rootMultiplicity α t) f g := by
  simp only [Angular,taylor_mul,taylor_C] at h ⊢
  rw [Nat.sub_right_comm]
  refine ⟨drop_order α ht h.1,drop_order α ht h.2.1,drop_order α ht ?_⟩
  rw [show C t*(C (localX α)*taylor (C β) f+Polynomial.X*taylor (C β) g)=
      C (localX α)*(C t*taylor (C β) f)+Polynomial.X*(C t*taylor (C β) g) by ring]
  exact h.2.2

theorem choose_divisor (pin : ι → k) (f g : B₀) :
    ∃ t : R₀, ∃ a b : B₀, t≠0 ∧ t.natDegree≤131071 ∧ f=C t*a ∧ g=C t*b ∧
      (t.natDegree=131071 ∨ ∀ i,¬(C (localX (pin i))∣a ∧ C (localX (pin i))∣b)) := by
  let P (l : ℕ) := ∃ t : R₀, t≠0 ∧ t.natDegree=l ∧ C t∣f ∧ C t∣g
  let S := (range 131072).filter P
  have hs : S.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by decide),1,one_ne_zero,natDegree_one,?_⟩⟩
    simp
  obtain ⟨t,ht,he,⟨a,hf⟩,⟨b,hg⟩⟩ := (mem_filter.mp (max'_mem S hs)).2
  have hl := mem_range.mp (mem_filter.mp (max'_mem S hs)).1
  refine ⟨t,a,b,ht,by omega,hf,hg,?_⟩
  by_cases h : t.natDegree=131071
  · exact Or.inl h
  right
  intro i hdiv
  obtain ⟨⟨f',h₁⟩,⟨g',h₂⟩⟩ := hdiv
  have h₀ : localX (pin i)≠0 := X_sub_C_ne_zero _
  have hm : t.natDegree+1∈S := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),t*localX (pin i),mul_ne_zero ht h₀,?_,?_,?_⟩
    · rw [natDegree_mul ht h₀,localX,natDegree_X_sub_C]
    · exact ⟨f',by rw [hf,h₁,map_mul,mul_assoc]⟩
    exact ⟨g',by rw [hg,h₂,map_mul,mul_assoc]⟩
  have := le_max' S _ hm
  omega

def block (f g : B₀) := ∃ t : R₀,t≠0 ∧ t.natDegree=131071 ∧ C t∣f ∧ C t∣g

theorem plane_budget (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hr : apart f g) (hf : high 131071 (9*131071+v) f) (hg : high 131071 (8*131071+v) g)
    (hd : f.natDegree ≤ 9) (he : g.natDegree ≤ 8)
    (hp : ∀ i, Angular (pin i) (msg i) (μ i) f g) :
    1310792 ≤ 12*(∑ i,(8-μ i))+17*v ∨ block f g := by
  obtain ⟨t,a,b,ht,hl,rfl,rfl,h⟩ := choose_divisor pin f g
  rcases h with h|h
  · exact Or.inr ⟨t,ht,h,dvd_mul_right ..,dvd_mul_right ..⟩
  rw [natDegree_C_mul ht] at hd he
  have hh : apart a b := fun P hP hn h₁ h₂ =>
    hr P hP hn (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
  have hr := reduced_budget hi hc hl hh h (divide_high hf ht) (divide_high hg ht) hd he
    (fun i => divide_angular ht (hp i))
  have hu : ∑ i,rootMultiplicity (pin i) t ≤ t.natDegree :=
    roots_bound hi ht (fun i _ => pow_rootMultiplicity_dvd ..)
  have hd' : (∑ i,(8-(μ i-rootMultiplicity (pin i) t))) ≤
      (∑ i,(8-μ i))+(∑ i,rootMultiplicity (pin i) t) := by
    rw [←sum_add_distrib];exact sum_le_sum fun _ _ => by omega
  exact Or.inl (by omega)

end Scalar7109.Plane
end
end ScalarDrift

section ScalarAngular
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Scalar7109.Plane
open Aster71 Aster71.Contact MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {a b c d e h i j l m n p q r s t u v w z L N δ : ℕ}
local notation "R₀" => Polynomial k
local notation "B₀" => Polynomial (Polynomial k)
local notation "Coord" => Fin 4
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "C₂" => Polynomial.C (R:=Polynomial k)
local notation "X₂" => Polynomial.X (R:=Polynomial k)
variable {f g : Polynomial (Polynomial k)} {F G H : Form k} {α β : k} {x : Shape}

def band (H : Form k) (i j l : ℕ) : B₀ :=
  ∑ x ∈ H.support, if x 1=i ∧ x 2=j ∧ x 3=l then C₂ (H.coeff x)*X₂^(x 0) else 0

def up : B₀ →ₐ[R₀] Form k := Polynomial.aeval (xx 0)

theorem band_source (hd : (band H i j l).coeff n ≠ 0) :
    ∃ x ∈ H.support,x 0=n ∧ x 1=i ∧ x 2=j ∧ x 3=l ∧
      H.coeff x = (band H i j l).coeff n := by
  let P := fun x : Shape => x 1=i ∧ x 2=j ∧ x 3=l
  have he : (band H i j l).coeff n =
      ∑ x ∈ H.support, if x 0=n ∧ P x then H.coeff x else 0 := by
    rw [band,← Polynomial.lcoeff_apply,map_sum]
    simp only [Polynomial.lcoeff_apply]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : P x
    · rw [if_pos h,Polynomial.coeff_C_mul_X_pow]
      simp [h,eq_comm]
    rw [if_neg h,Polynomial.coeff_zero]
    simp [h]
  obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero ((ne_of_eq_of_ne he.symm hd))
  split at hne
  next hh =>
    refine ⟨x,hx,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,?_⟩
    rw [he,sum_eq_single_of_mem x hx,if_pos hh]
    intro y _ hy
    rw [if_neg]
    rintro ⟨hy₀,hy₁,hy₂,hy₃⟩
    obtain ⟨hx₀,hx₁,hx₂,hx₃⟩ := hh
    apply hy
    ext i
    fin_cases i <;> simp [hx₀,hx₁,hx₂,hx₃,hy₀,hy₁,hy₂,hy₃]
  exact False.elim (hne rfl)

theorem band_degree (hb : H.totalDegree=10) :
    (band H i j l).natDegree ≤ 10-i-j-l := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra h
  obtain ⟨x,hx,h₀,h₁,h₂,h₃,_⟩ := band_source h
  have : x.degree ≤ H.totalDegree := le_totalDegree hx
  rw [deg_eq] at this
  omega

theorem band_high (hd : Raw.altitude 131071 H ≤ 1310710+v) :
    high 131071 (131071*(10-(i+j+l))+v) (band H i j l) := by
  intro n hn
  obtain ⟨x,hx,h₀,h₁,h₂,h₃,he⟩ := band_source hn
  have := (Raw.ceiling 131071 H _ hx).trans hd
  rw [deg_eq,he] at this
  omega

theorem expansion (hu : Raw.index H=4) (hp : DoubleCut.topPair H=1) :
    H = up (band H 0 0 0) +
      up (band H 1 0 0)*xx 1 +
      up (band H 2 0 0)*xx 1^2 +
      up (band H 3 0 0)*xx 1^3 +
      up (band H 4 0 0)*xx 1^4 +
      up (band H 0 1 0)*xx 2 +
      up (band H 1 1 0)*xx 1*xx 2 +
      up (band H 2 1 0)*xx 1^2*xx 2 +
      up (band H 0 0 1)*xx 3 +
      up (band H 1 0 1)*xx 1*xx 3 := by
  conv => lhs;rw [H.as_sum]
  simp only [band, map_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
  have hr : Finsupp.weight DoubleCut.tag x ≤ DoubleCut.topPair H := Finset.le_sup hx
  rw [ord_eq] at hw
  rw [DoubleCut.tag_eq] at hr
  have hs : (x 1=0 ∧ x 2=0 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=0 ∧ x 3=0) ∨
      (x 1=2 ∧ x 2=0 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=0) ∨
      (x 1=4 ∧ x 2=0 ∧ x 3=0) ∨
      (x 1=0 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=2 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=0 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=1 ∧ x 2=0 ∧ x 3=1) := by omega
  rcases hs with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
    simp [mono_eq,h₁,h₂,h₃,up,algebraMap_eq]

theorem partial_up (a : Coord) (ha : a ≠ 0) (f : B₀) : pderiv a (up f)=0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,zero_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [up,algebraMap_eq,pderiv_pow,pderiv_X_of_ne (Ne.symm ha)]

theorem separant (hu : Raw.index H=4) (hp : DoubleCut.topPair H=1) :
    pderiv 3 H = up (band H 0 0 1) + up (band H 1 0 1)*xx 1 := by
  conv => lhs;rw [expansion hu hp]
  simp [partial_up 3 (by decide),pderiv_X,pderiv_pow]

theorem sideways_var (α β : k) (i : Coord) :
    lineX α*tube α β (pderiv 1 (xx i)) + 2*tube α β (pderiv 2 (xx i)) =
      lineX α*pderiv 0 (tube α β (xx i)) - pderiv 1 (tube α β (xx i)) := by
  have h₂ (j : Coord) : pderiv j (2:Form k)=0 := by rw [←map_ofNat cc,pderiv_C]
  have h₆ (j : Coord) : pderiv j (6:Form k)=0 := by rw [←map_ofNat cc,pderiv_C]
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,h₂,h₆] <;> ring

theorem sideways (α β : k) (F : Form k) :
    lineX α*tube α β (pderiv 1 F) + 2*tube α β (pderiv 2 F) =
      lineX α*pderiv 0 (tube α β F) - pderiv 1 (tube α β F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    linear_combination hf + hg
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    linear_combination tube α β (xx i)*hf + tube α β F*sideways_var α β i

theorem along_sideways (h : lineX α^j ∣ tube α β F) :
    lineX α^j ∣ tube α β (lineX α*pderiv 1 F+2*pderiv 2 F) := by
  rw [map_add,map_mul,map_mul,show tube α β (lineX α) = lineX α from tube_C α β _,map_ofNat]
  change lineX α^j ∣ lineX α*tube α β (pderiv 1 F)+2*tube α β (pderiv 2 F)
  rw [sideways]
  exact dvd_sub (dvd_mul_of_dvd_right (partial_local _ h) _) (partial_local _ h)

def flatAt : Form k →ₐ[R₀] B₀ := MvPolynomial.aeval ![X₂,0,0,0]

def scaleAt (α : k) : B₀ →ₐ[R₀] B₀ := Polynomial.aeval (C₂ (localX α)*X₂)

theorem scale_coeff (α : k) (f : B₀) (i : ℕ) :
    (scaleAt α f).coeff i = localX α ^ i * f.coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,Polynomial.coeff_add,Polynomial.coeff_add,hp,hq,mul_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [scaleAt,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,mul_pow,← mul_assoc,
      Polynomial.algebraMap_eq,←map_pow,←map_mul,Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split <;> simp_all [mul_comm]

theorem scaled_order (h : C₂ (localX α)^j ∣ scaleAt α f) : vanish (localX α) j f := by
  rw [←map_pow,Polynomial.C_dvd_iff_dvd_coeff] at h
  intro i
  specialize h i
  rw [scale_coeff] at h
  by_cases he : i≤j
  · rw [←Nat.add_sub_of_le he,pow_add] at h
    exact (mul_dvd_mul_iff_left (pow_ne_zero i (Polynomial.X_sub_C_ne_zero α))).mp h
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _

theorem flat_up (α β : k) (f : B₀) :
    flatAt (tube α β (up f)) = scaleAt α (Polynomial.taylor (Polynomial.C β) f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial n c =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.taylor_mul,
      Polynomial.taylor_C,Polynomial.taylor_apply,Polynomial.pow_comp,Polynomial.X_comp]
    simp [flatAt,up,tube_C,tube_X,lead,lineX,scaleAt,algebraMap_eq,Polynomial.algebraMap_eq,add_comm]

theorem flat_order (h : lineX α^j ∣ tube α β F) : C₂ (localX α)^j ∣ flatAt (tube α β F) := by
  have hh := map_dvd flatAt h
  simpa [lineX,flatAt,Polynomial.algebraMap_eq] using hh

set_option maxHeartbeats 130000 in
theorem angular_parts (h : lineX α^(j-1) ∣ tube α β (up f+up g*xx 1)) :
    Angular α β j f g := by
  have ht := along_sideways h
  simp only [map_add,pderiv_mul,partial_up 1 (by decide),partial_up 2 (by decide),
    pderiv_X,Pi.single_eq_same,Pi.single_eq_of_ne (show (1:Coord) ≠ 2 by decide),
    mul_one,mul_zero,zero_mul,add_zero,zero_add] at ht
  rw [map_mul,show tube α β (lineX α) = lineX α from tube_C α β _] at ht
  have hh : lineX α^(j-2) ∣ tube α β (up g) := by
    rw [show j-2 = j-1-1 by omega]
    apply cancel_line (w:=1)
    rw [pow_one]
    exact ht
  have hb := flat_order hh
  rw [flat_up] at hb
  have hc := flat_order h
  have hy : flatAt (tube α β (xx 1)) = X₂ := by simp [tube_X,flatAt]
  rw [map_add,map_mul,map_add,map_mul,flat_up,flat_up,hy] at hc
  simp only [Angular]
  refine ⟨scaled_order ?_,scaled_order hb,scaled_order ?_⟩
  · exact (dvd_add_left (dvd_mul_of_dvd_left hb X₂)).mp
      ((pow_dvd_pow _ (by omega : j-2≤j-1)).trans hc)
  rw [map_add,map_mul,map_mul]
  have hx : scaleAt α X₂ = C₂ (localX α)*X₂ := Polynomial.aeval_X _
  have hu : scaleAt α (C₂ (localX α))=C₂ (localX α) := Polynomial.aeval_C ..
  rw [hx,hu,mul_assoc,mul_comm X₂,←mul_add]
  refine (pow_dvd_pow _ (by omega : j≤1+(j-1))).trans ?_
  rw [pow_add,pow_one]
  exact mul_dvd_mul dvd_rfl hc

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} [CharP k 2130706433]

theorem data (hu : Raw.index H=4) (hp : DoubleCut.topPair H=1)
    (hh : Precision α β H j) : Angular α β j (band H 0 0 1) (band H 1 0 1) := by
  apply angular_parts
  rw [←separant hu hp]
  exact partial_drop hh.divides

theorem reduce (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hp : DoubleCut.topPair H=1)
    (hh : ∀ i, Precision (pin i) (msg i) H (μ i)) (hd : Raw.altitude 131071 H ≤ 1310710+v) :
    1310792 ≤ 12*(∑ i,(8-μ i))+17*v ∨
    block (band H 0 0 1) (band H 1 0 1) ∨
    ∃ D : B₀,Prime D ∧ D.natDegree≠0 ∧ D∣band H 0 0 1 ∧ D∣band H 1 0 1 := by
  by_cases ha : apart (band H 0 0 1) (band H 1 0 1)
  · exact (plane_budget hi hc ha (band_high hd) (band_high hd)
      (band_degree hb) (band_degree hb) (fun i => data hu hp (hh i))).imp_right Or.inl
  unfold apart at ha
  push Not at ha
  exact Or.inr (Or.inr ha)

end Scalar7109.Plane
end
end ScalarAngular

section ScalarPower
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
open Aster71

noncomputable section
namespace Aster71.Bevel.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} [CharP k 2130706433]

def bonus (i : ℕ) := (1310792-17*(i-1310710)+11)/12
def powerTicket (a w z p y l r m e U f i δ : ℕ) :=
  meter a w z p y l r m e U f && decide (
    262144*U ≤ 262144*δ + (bonus i)*f)

theorem separate_power (hh : Raw.Atom R H) (hi : Function.Injective pin)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (ht : Clipped.endWeight H=1)
    (hr : DoubleCut.topPair H=r) (hs : topSlope H=l)
    (hP : bonus (altitude 131071 H) ≤ ∑ i,(8-μ i))
    (hm : powerTicket a w z p Y₀ l r m e n f (altitude 131071 H) δ=true)
    (hg : advantage a w z p Y₀ l r q (altitude 131071 H) δ) :
    ∃ F ∈ physical k a w w 131071 q,¬H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F := by
  have hf : H ∈ frame k 10 4 1 r l :=
    joint_box.mpr ⟨hb.le,hu.le,ht.le,hr.le,hs.le⟩
  rw [powerTicket,Bool.and_eq_true,decide_eq_true_eq] at hm
  have h₀ : volume a w z p (a+w-Y₀) 131071 q ≤ 262144*δ +
      finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z p (a+w-Y₀) 131071 q) := by
    let col₁ i := column w (z-1) (m-e*μ i) (μ i)
    let col₂ i := column w (p-r) (m-e*μ i) (μ i)
    let col₃ i := height a w z p Y₀ r (m-e*μ i) (μ i)-l
    let g (i : ι) := modTestC H (pin i) (msg i) (a-10) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
    let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
      (a-10) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
    let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
    let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
    let S := stock k a w z p (a+w-Y₀) 131071 q
    have ha := simultaneous (V:=stock k a w z p (a+w-Y₀) 131071 q)
      (W:=reserveC pin msg (fun i => m-e*μ i) H a w z p (a+w-Y₀) 131071 q) (P:=T) g (by
        intro F hF ha
        refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
        obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (ha i)
        exact ⟨G,hg⟩)
    rw [stock_dim] at ha
    refine ha.trans (Nat.add_le_add_right ?_ _)
    have hlocal : (∑ i,finrank k (S.map (g i))) + (∑ i,(8-μ i))*f ≤ 262144*n := by
      rw [sum_mul,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
      refine sum_le_sum fun i _ => local_fee hf hu hm.1 (hp i) ?_ 131071 q
      have := contact_bound hh (hp i).divides
      omega
    have hsum := Nat.mul_le_mul_right f hP
    have hnum := hm.2
    change (∑ i,finrank k (S.map (g i))) ≤ 262144*δ
    omega
  by_contra! h
  have he : reserveC pin msg (fun i => m-e*μ i) H a w z p (a+w-Y₀) 131071 q ≤
      multipleC H a w z p (a+w-Y₀) 1 r l 131071 q := by
    intro F hF
    obtain ⟨hS,hc⟩ := in_reserveC.mp hF
    apply factor_physicalC (.inl ht) (.inl hr) (.inl hs) hS
    by_contra hn
    exact h F (stock_full hS) hn hc
  have h₁ := (Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
  rw [hb,hu] at h₁
  exact (show ¬ volume a w z p (a+w-Y₀) 131071 q ≤ _ from Nat.not_le.mpr hg)
    (h₀.trans (Nat.add_le_add_left h₁ _))



end Aster71.Bevel.Four
end

section
noncomputable section
namespace Scalar7109.Window
open Scalar7109.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}

variable {zCap P G U f : ℕ}
def powerTest (G r i l a w zCap P y m e δ f U : ℕ) :=
  decide ((131071≤178344 ∧ e*(l+178344-131071)+l≤m*178344) ∧
    131071*a≤Contact.limitAt 131071 l m e ∧ (a ≤ 170000 ∧ w ≤ 73500)) &&
  Four.powerTicket a w zCap P y G r m e U f l δ &&
  Four.volumeTest a w zCap P y G r (Contact.limitAt 131071 i m e) i δ &&
  Four.volumeTest a w zCap P y G r (Contact.limitAt 131071 l m e) l δ

def canPower (G r j : ℕ) := ∃ a w zCap P y m e U f δ,
    Four.powerTicket a w zCap P y G r m e U f j δ=true ∧
    Four.advantage a w zCap P y G r (Contact.limitAt 131071 j m e) j δ ∧
    (a ≤ 170000 ∧ w ≤ 73500)

theorem power_sound (h : powerTest G r i l a w zCap P y m e δ f U=true)
    (hi : i≤j) (hl : j≤l) : canPower G r j := by
  simp only [powerTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed 131071 l m e at h₃
  refine ⟨a,w,zCap,P,y,m,e,U,f,δ,?_,?_,hb⟩
  · rw [Four.powerTicket,Bool.and_eq_true,decide_eq_true_eq] at hm ⊢
    refine ⟨hm.1,hm.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right f ?_) _)⟩
    unfold Four.bonus;omega
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q 131071) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : 131071*a≤Contact.limitAt 131071 k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.pairHi (a-10) (w-4) (zCap-1) (P-r) (a+w-y-G) 131071)
  exact hr.strict (hx.pairEq (w:=w) zCap P (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (Four.volume_sound h₁) (Four.volume_sound h₂)


set_option maxHeartbeats 160000000 in
theorem power_rows (hi : 1310710 ≤ j) (hl : j ≤ 1382449) : canPower 12 1 j := by
  by_cases h1311960 : j ≤ 1311960
  · exact power_sound (i:=1310710) (l:=1311960) (a:=165308) (w:=73279) (zCap:=20275) (P:=34268) (y:=27602) (m:=153105) (e:=4148) (δ:=13595496036578363848) (f:=57508825422349179) (U:=13619070916787472152) (by decide +kernel) (by omega) (by omega)
  by_cases h1313319 : j ≤ 1313319
  · exact power_sound (i:=1311961) (l:=1313319) (a:=165605) (w:=73407) (zCap:=20314) (P:=34314) (y:=27638) (m:=153415) (e:=4156) (δ:=13698754435669415362) (f:=57911842732933357) (U:=13722069263193621858) (by decide +kernel) (by omega) (by omega)
  by_cases h1314889 : j ≤ 1314889
  · exact power_sound (i:=1313320) (l:=1314889) (a:=165372) (w:=73401) (zCap:=20306) (P:=34285) (y:=27611) (m:=153266) (e:=4154) (δ:=13665970436787915050) (f:=57861442596040557) (U:=13688774083710693134) (by decide +kernel) (by omega) (by omega)
  by_cases h1316732 : j ≤ 1316732
  · exact power_sound (i:=1314890) (l:=1316732) (a:=165418) (w:=73436) (zCap:=20236) (P:=34323) (y:=27535) (m:=153358) (e:=4156) (δ:=13693528669808732089) (f:=57943063138684442) (U:=13715787361002090703) (by decide +kernel) (by omega) (by omega)
  by_cases h1318898 : j ≤ 1318898
  · exact power_sound (i:=1316733) (l:=1318898) (a:=164786) (w:=73191) (zCap:=20255) (P:=34212) (y:=27413) (m:=152836) (e:=4142) (δ:=13515056200049195285) (f:=57171257845097994) (U:=13536349082652613453) (by decide +kernel) (by omega) (by omega)
  by_cases h1321435 : j ≤ 1321435
  · exact power_sound (i:=1318899) (l:=1321435) (a:=164991) (w:=73371) (zCap:=20233) (P:=34275) (y:=27390) (m:=153115) (e:=4151) (δ:=13625229787223052737) (f:=57693803110747141) (U:=13645926303453565548) (by decide +kernel) (by omega) (by omega)
  by_cases h1324390 : j ≤ 1324390
  · exact power_sound (i:=1321436) (l:=1324390) (a:=164415) (w:=73169) (zCap:=20259) (P:=34204) (y:=27253) (m:=152668) (e:=4139) (δ:=13477483084797842972) (f:=57048366530373949) (U:=13497037096630475763) (by decide +kernel) (by omega) (by omega)
  by_cases h1327807 : j ≤ 1327807
  · exact power_sound (i:=1324391) (l:=1327807) (a:=164769) (w:=73390) (zCap:=20359) (P:=34314) (y:=27214) (m:=153100) (e:=4151) (δ:=13638941848511288317) (f:=57727322268164444) (U:=13657662533023087922) (by decide +kernel) (by omega) (by omega)
  by_cases h1331724 : j ≤ 1331724
  · exact power_sound (i:=1327808) (l:=1331724) (a:=164472) (w:=73407) (zCap:=20350) (P:=34306) (y:=27130) (m:=152965) (e:=4150) (δ:=13617190455117874354) (f:=57649015747384539) (U:=13634665444964425934) (by decide +kernel) (by omega) (by omega)
  by_cases h1336168 : j ≤ 1336168
  · exact power_sound (i:=1331725) (l:=1336168) (a:=164256) (w:=73437) (zCap:=20378) (P:=34297) (y:=27037) (m:=152910) (e:=4150) (δ:=13617812199015050364) (f:=57761870174680866) (U:=13633934332334680222) (by decide +kernel) (by omega) (by omega)
  by_cases h1341151 : j ≤ 1341151
  · exact power_sound (i:=1336169) (l:=1341151) (a:=163895) (w:=73400) (zCap:=20409) (P:=34238) (y:=26925) (m:=152737) (e:=4147) (δ:=13572515898239574434) (f:=57600953524880016) (U:=13587041822295142244) (by decide +kernel) (by omega) (by omega)
  by_cases h1346660 : j ≤ 1346660
  · exact power_sound (i:=1341152) (l:=1346660) (a:=163673) (w:=73421) (zCap:=20245) (P:=34250) (y:=26735) (m:=152702) (e:=4147) (δ:=13565766634768218315) (f:=57576166740105371) (U:=13578572271462611867) (by decide +kernel) (by omega) (by omega)
  by_cases h1351755 : j ≤ 1351755
  · exact power_sound (i:=1346661) (l:=1351755) (a:=162139) (w:=72901) (zCap:=20191) (P:=34035) (y:=26525) (m:=151442) (e:=4115) (δ:=13158807267168404139) (f:=55854486721948036) (U:=13169692056859098709) (by decide +kernel) (by omega) (by omega)
  by_cases h1357754 : j ≤ 1357754
  · exact power_sound (i:=1351756) (l:=1357754) (a:=162452) (w:=73198) (zCap:=20271) (P:=34175) (y:=26379) (m:=151929) (e:=4130) (δ:=13351233338895658841) (f:=56670681635955266) (U:=13360439860192466804) (by decide +kernel) (by omega) (by omega)
  by_cases h1363285 : j ≤ 1363285
  · exact power_sound (i:=1357755) (l:=1363285) (a:=161413) (w:=72901) (zCap:=20267) (P:=34023) (y:=26225) (m:=151143) (e:=4111) (δ:=13108060441860783197) (f:=55681388324525950) (U:=13115442032158687882) (by decide +kernel) (by omega) (by omega)
  by_cases h1368682 : j ≤ 1368682
  · exact power_sound (i:=1363286) (l:=1368682) (a:=161699) (w:=73155) (zCap:=20390) (P:=34127) (y:=26220) (m:=151581) (e:=4124) (δ:=13278214255955114359) (f:=56456270054544691) (U:=13284051901127609203) (by decide +kernel) (by omega) (by omega)
  by_cases h1374002 : j ≤ 1374002
  · exact power_sound (i:=1368683) (l:=1374002) (a:=161024) (w:=73017) (zCap:=20267) (P:=34047) (y:=26096) (m:=151128) (e:=4114) (δ:=13142659163003139368) (f:=55928701842426154) (U:=13146834230013463607) (by decide +kernel) (by omega) (by omega)
  by_cases h1379205 : j ≤ 1379205
  · exact power_sound (i:=1374003) (l:=1379205) (a:=161470) (w:=73448) (zCap:=20444) (P:=34270) (y:=26053) (m:=151736) (e:=4134) (δ:=13406569621453209469) (f:=57146949262239754) (U:=13409228982850189994) (by decide +kernel) (by omega) (by omega)
  exact power_sound (i:=1379206) (l:=1382449) (a:=159717) (w:=72801) (zCap:=20315) (P:=33950) (y:=25903) (m:=150210) (e:=4095) (δ:=12906733464848744706) (f:=55103039210481829) (U:=12908331626191812994) (by decide +kernel) (by omega) (by omega)
end Scalar7109.Window
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Scalar7109.Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Aster71.Bevel Aster71.Bevel.Flat

theorem power_reject (h : Rich fam jets R H 19900000000000000) (g : Source ρ fam R E)
    (hd : Fits fam 131071) (hb : H.totalDegree=10) (hu : Raw.index H=4)
    (hp : Aster71.DoubleCut.topPair H=1) (hs : topSlope H=12)
    (hl : altitude 131071 H<1382450)
    (hpc : ∀ μ : _ → ℕ, (∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i)) →
      Four.bonus (altitude 131071 H) ≤ ∑ i,(8-μ i)) : False := by
  have hi := altitude_degree 131071 h.prime.ne_zero
  rw [hb] at hi
  have cert : Window.canPower (topSlope H) (Aster71.DoubleCut.topPair H) (altitude 131071 H) := by
    rw [hp,hs];exact Window.power_rows hi (by omega)
  have hd' : pderiv 3 H ≠ 0 := by
    intro hzero
    apply h.full.derivative
    rw [pderiv_map,hzero,map_zero]
  have ht : Aster71.Clipped.endWeight H = 1 := by
    have he := Four.cap_four hu
    have hh : Aster71.Clipped.endWeight H ≠ 0 := by
      rw [Aster71.Clipped.endWeight_eq]
      exact fun hh => hd' (pderiv_eq_zero_of_degreeOf_eq_zero hh)
    omega
  obtain ⟨a,w,zCap,P,y,m,e,U,f,δ,hm,hg,hc⟩ := cert
  choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  have ha : Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩
  have hprec : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := Four.separate_power ha (grid_inj ρ) hprec IRSProfile.card_index hb hu ht rfl rfl (hpc _ hprec) hm hg
  change F ∈ physical k a w w 131071 (limitAt 131071 (altitude 131071 H) m e) at hF
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb₀,hh⟩ := (physical_iff hp).mp hF
  refine (show ¬ 19900000000000000 < 18730000000000000 by decide) (regular_graph h g hb hu hc.1 hc.2 hb₀ hn ?_)
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh


open Plane
theorem common_factor (g : Source ρ fam R E) (h : Rich fam jets R H 19900000000000000)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hd : Fits fam 131071) :
    Aster71.DoubleCut.topPair H = 1 ∧ topSlope H = 12 ∧ altitude 131071 H < 1382450 ∧
    (Plane.block (band H 0 0 1) (band H 1 0 1) ∨
    ∃ D : Polynomial (Polynomial k), Prime D ∧ D.natDegree≠0 ∧ D∣band H 0 0 1 ∧ D∣band H 1 0 1) := by
  obtain ⟨hp,hs,hl⟩ := slope_twelve g h hb hu hd
  refine ⟨hp,hs,hl,?_⟩
  by_contra hn
  apply power_reject h g hd hb hu hp hs hl
  intro μ hμ
  have he : Aster71.Raw.altitude 131071 H ≤ 1310710+(altitude 131071 H-1310710) := by
    change altitude 131071 H ≤ _
    omega
  have := (Plane.reduce (grid_inj ρ) IRSProfile.card_index hb hu hp hμ he).resolve_right hn
  unfold Four.bonus
  omega
end Scalar7109.Contact
end
end
end ScalarPower

section ScalarWeight
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
open Aster71

noncomputable section
namespace Aster71.Bevel.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}


def upperTest (a w z p y l r m : ℕ) :=
  decide (10≤a ∧ 4≤w ∧ 1≤z ∧ r≤p ∧ l≤a+w-y) &&
  Flat.hotTest (a-10) (w-4) m && hotTest (a-10) (w-4) (z-1) (p-r) m

theorem tilted_fee [CharP k 2130706433] (hH : H ∈ frame k 10 4 1 r l)
    (hu : Raw.index H=4) (h : upperTest a w z p Y₀ l r m=true)
    (hp : Precision α β H j) (he : testOne a w z p Y₀ l r e j n=true) (hm : e≤m) (d N : ℕ) :
    localRank H α β a w z p Y₀ d N e (column w (z-1) e j) (column w (p-r) e j)
      (height a w z p Y₀ r e j-l) ≤ n := by
  simp only [upperTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hw,hz,hr,hl⟩,ht⟩,hc⟩ := h
  unfold testOne at he
  unfold column height
  by_cases h0 : bare w e j
  · simp only [if_pos h0] at he ⊢
    unfold localRank
    obtain ⟨t,ht,hB⟩ := Flat.hotTest_sound ht
    simp only [Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨hy,hi,hv⟩,hs⟩ := he
    have hc' : a+w-Y₀ ≤ Flat.localCap 10 4 a w Y₀ e :=
      Nat.sub_le_sub_left (min_le_left ..) _
    have hb' : H ∈ frame k 10 4 4 4 l :=
      joint_box.mpr ⟨(joint_box.mp hH).1, hu.le, (index_caps H).1.trans hu.le,
        (index_caps H).2.trans hu.le,(joint_box.mp hH).2.2.2.2⟩
    have hl' : stock k a w z p (a+w-Y₀) d N ≤
        frame k a w w w (Flat.localCap 10 4 a w Y₀ e) := by
      intro P hP
      obtain ⟨h₁,h₂,_,_,h₅⟩ := joint_box.mp (stock_le hP)
      exact joint_box.mpr ⟨h₁,h₂,(index_caps P).1.trans h₂,(index_caps P).2.trans h₂,h₅.trans hc'⟩
    have hx := modTest_boundC hb' hb hw hw hw (hl.trans hc') hp hB
      (show e-j ≤ t by omega) _ hl'
    apply Nat.le_of_add_le_add_right
    refine hx.trans ?_
    unfold Flat.localCap
    rw [show a+w-Flat.localTrim 10 4 a w Y₀ e-l =
        a-10+(w-4)-(Flat.localTrim 10 4 a w Y₀ e+l-14) by omega]
    exact Flat.step_sound (Flat.plain_of hi) (Flat.plain_of hv) hs
  simp only [if_neg h0] at he ⊢
  unfold localRank
  obtain ⟨t,hm₀,hB⟩ := hotTest_sound hc
  simp only [clipped,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hy,hs⟩,hi⟩,hv⟩,he⟩ := he
  have hc' : a+w-Y₀ ≤ a+w-trim a w z p Y₀ r e j :=
    Nat.sub_le_sub_left (min_le_left ..) _
  have hl' : stock k a w z p (a+w-Y₀) d N ≤
      frame k a w z p (a+w-trim a w z p Y₀ r e j) := by
    intro P hP
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := joint_box.mp (stock_le hP)
    exact joint_box.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans hc'⟩
  have hx := modTest_boundC hH hb hw hz hr (hl.trans hc') hp hB
    (show e-j ≤ t by omega) _ hl'
  apply Nat.le_of_add_le_add_right
  refine hx.trans ?_
  rw [show a+w-trim a w z p Y₀ r e j-l =
    a-10+(w-4)-(trim a w z p Y₀ r e j+l-14) by omega]
  exact rebate_sound hs (fit_sound hi) (fit_sound hv) he

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} [CharP k 2130706433]


variable {c B : ℕ} {σ : ι → ℕ} {weight : ℕ → ℕ → ℕ} {width : ℕ → ℕ}

def depth (m e c j s : ℕ) := m-e*j+c*s

def tilt (a w z p y l r m e c U f M : ℕ) (width : ℕ → ℕ) (weight : ℕ → ℕ → ℕ) :=
  upperTest a w z p y l r M &&
  Flat.check (fun j => Flat.check (fun s => decide (depth m e c j s ≤ M) &&
    testOne a w z p y l r (depth m e c j s) j (U+weight j s*f)) (width j+1)) 15

theorem tilted_separate (hh : Raw.Atom R H) (hi : Function.Injective pin)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (ht : Clipped.endWeight H=1)
    (hr : DoubleCut.topPair H=r) (hs : topSlope H=l)
    (hw : ∀ i, σ i ≤ width (μ i)) (hP : ∑ i,weight (μ i) (σ i) ≤ B)
    (hm : tilt a w z p Y₀ l r m e c n f t width weight=true)
    (hB : 262144*n+B*f ≤ 262144*δ)
    (hg : advantage a w z p Y₀ l r q (altitude 131071 H) δ) :
    ∃ F ∈ physical k a w w 131071 q,¬H ∣ F ∧ congruent pin msg (fun i => depth m e c (μ i) (σ i)) H F := by
  have hf : H ∈ frame k 10 4 1 r l :=
    joint_box.mpr ⟨hb.le,hu.le,ht.le,hr.le,hs.le⟩
  rw [tilt,Bool.and_eq_true] at hm
  have h₀ : volume a w z p (a+w-Y₀) 131071 q ≤ 262144*δ +
      finrank k (reserveC pin msg (fun i => depth m e c (μ i) (σ i)) H a w z p (a+w-Y₀) 131071 q) := by
    let col₁ i := column w (z-1) (depth m e c (μ i) (σ i)) (μ i)
    let col₂ i := column w (p-r) (depth m e c (μ i) (σ i)) (μ i)
    let col₃ i := height a w z p Y₀ r (depth m e c (μ i) (σ i)) (μ i)-l
    let g (i : ι) := modTestC H (pin i) (msg i) (a-10) (w-4) (col₁ i) (col₂ i) (col₃ i) (depth m e c (μ i) (σ i))
    let T (i : ι) := Image (pin i) (depth m e c (μ i) (σ i)) ⧸ shadowC H (pin i) (msg i)
      (a-10) (w-4) (col₁ i) (col₂ i) (col₃ i) (depth m e c (μ i) (σ i))
    let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
    let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
    let S := stock k a w z p (a+w-Y₀) 131071 q
    have ha := simultaneous (V:=stock k a w z p (a+w-Y₀) 131071 q)
      (W:=reserveC pin msg (fun i => depth m e c (μ i) (σ i)) H a w z p (a+w-Y₀) 131071 q) (P:=T) g (by
        intro F hF ha
        refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
        obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (ha i)
        exact ⟨G,hg⟩)
    rw [stock_dim] at ha
    refine ha.trans (Nat.add_le_add_right ?_ _)
    have hlocal : (∑ i,finrank k (S.map (g i))) ≤ 262144*n + (∑ i,weight (μ i) (σ i))*f := by
      rw [sum_mul,←hc,←card_univ,←smul_eq_mul,←sum_const,←sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have hj : μ i<15 := by
        have := contact_bound hh (hp i).divides
        omega
      have hj₀ := Flat.checked hm.2 hj
      have hs := Flat.checked hj₀ (Nat.lt_succ_of_le (hw i))
      rw [Bool.and_eq_true,decide_eq_true_eq] at hs
      exact tilted_fee hf hu hm.1 (hp i) hs.2 hs.1 131071 q
    exact hlocal.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hP) _).trans hB)
  by_contra! h
  have he : reserveC pin msg (fun i => depth m e c (μ i) (σ i)) H a w z p (a+w-Y₀) 131071 q ≤
      multipleC H a w z p (a+w-Y₀) 1 r l 131071 q := by
    intro F hF
    obtain ⟨hS,hc⟩ := in_reserveC.mp hF
    apply factor_physicalC (.inl ht) (.inl hr) (.inl hs) hS
    by_contra hn
    exact h F (stock_full hS) hn hc
  have h₁ := (Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
  rw [hb,hu] at h₁
  exact (show ¬ volume a w z p (a+w-Y₀) 131071 q ≤ _ from Nat.not_le.mpr hg)
    (h₀.trans (Nat.add_le_add_left h₁ _))




def allowance (i m e c D : ℕ) := m*178344-e*(i+178344-131071)+c*D

theorem cofactor_sum {D : Form k} {P : Polynomial k} {J : Finset ι}
    (hi : Function.Injective pin) (hp : P.natDegree≤131071)
    (hits : ∀ i ∈ J,P.eval (pin i) = msg i) (hc : J.card=178344)
    (hh : ∀ i,Precision (pin i) (msg i) H (μ i)) (hs : eval (state P) (pderiv 3 H) ≠ 0)
    (hd : D ∣ pderiv 3 H)
    (hv : ∀ i, σ i < μ i → Precision (pin i) (msg i) D (σ i)) :
    (∑ i ∈ J,μ i)+Raw.altitude 131071 D ≤
      (∑ i ∈ J,σ i)+(Raw.altitude 131071 H+178344-131071) := by
  have hn : pderiv 3 H ≠ 0 := fun he => hs (by rw [he,map_zero])
  have ha := partial_height 3 hn 131071
  obtain ⟨B,hB⟩ := hd
  rw [hB] at hn ha hs
  rw [map_mul] at hs
  rw [Raw.altitude_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at ha
  have hdiv (i : ι) : lineX (pin i)^(μ i-1-σ i) ∣ tube (pin i) (msg i) B := by
    by_cases h : σ i < μ i
    · have ht := partial_drop (hh i).divides
      rw [hB] at ht
      by_cases hzero : μ i-1≤σ i
      · rw [Nat.sub_eq_zero_of_le hzero,pow_zero];exact one_dvd _
      exact (hv i h).cancel.mp ht
    rw [Nat.sub_eq_zero_of_le (by omega : μ i-1≤σ i),pow_zero];exact one_dvd _
  have he := (roots_bound (J:=J) (μ:=fun i => μ i-1-σ i) hi (right_ne_zero_of_mul hs)
    (fun i h => read_order (hits i h) (hdiv i))).trans (read_degree hp _)
  have hu : (∑ i ∈ J,μ i) ≤ (∑ i ∈ J,(μ i-1-σ i))+(∑ i ∈ J,σ i)+178344 := by
    rw [←hc,show J.card=∑ _i ∈ J,(1:ℕ) by simp,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum fun _ _ => by omega
  omega

theorem weighted_vanish {D : Form k} {P : Polynomial k} {J : Finset ι} {d₀ : ℕ}
    (hi : Function.Injective pin) (hp : P.natDegree≤131071)
    (hits : ∀ i ∈ J,P.eval (pin i) = msg i) (hc : J.card=178344)
    (hh : ∀ i,Precision (pin i) (msg i) H (μ i)) (hs : eval (state P) (pderiv 3 H) ≠ 0)
    (hd : D ∣ pderiv 3 H)
    (hv : ∀ i, σ i < μ i → Precision (pin i) (msg i) D (σ i))
    (hD : d₀ ≤ Raw.altitude 131071 D) (he : c ≤ e)
    (hl : e*(Raw.altitude 131071 H+178344-131071)≤m*178344)
    (hz : eval (state P) H = 0)
    (hf : congruent pin msg (fun i => depth m e c (μ i) (σ i)) H F)
    (hb : Raw.altitude 131071 F < allowance (Raw.altitude 131071 H) m e c d₀) :
    eval (state P) F = 0 := by
  have hw := cofactor_sum hi hp hits hc hh hs hd hv
  have hr := regular_sum hi hp hits hh hs
  rw [hc] at hr
  have h₁ := Nat.mul_le_mul_left c hw
  have h₂ := Nat.mul_le_mul_left (e-c)
    (show ∑ i ∈ J,μ i ≤ Raw.altitude 131071 H+178344-131071 by omega)
  rw [Nat.mul_add,Nat.mul_add] at h₁
  rw [Nat.sub_mul,Nat.sub_mul] at h₂
  have := Nat.mul_le_mul_left c hD
  have ha := sum_shortfall J μ e m
  rw [hc] at ha
  by_contra hn
  have hroot : (∑ i ∈ J,depth m e c (μ i) (σ i)) ≤ Raw.altitude 131071 F := by
    refine (roots_bound hi hn ?_).trans (read_degree hp F)
    intro i h
    obtain ⟨G,hG⟩ := hf i
    have hh := read_order (hits i h) hG
    rwa [map_sub,map_mul,hz,zero_mul,sub_zero] at hh
  simp only [depth,sum_add_distrib,←mul_sum] at hroot
  have := Nat.mul_le_mul_right (Raw.altitude 131071 H+178344-131071) he
  unfold allowance at hb
  omega

end Aster71.Bevel.Four
end
section
noncomputable section
namespace Scalar7109.Window
open Scalar7109.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}

variable {zCap P G U f : ℕ}

open Four
variable {d₀ c M B : ℕ} {width : ℕ → ℕ} {weight : ℕ → ℕ → ℕ}

def roomTest (d₀ c B i l a w zCap P y m e δ f U M : ℕ)
    (width : ℕ → ℕ) (weight : ℕ → ℕ → ℕ) :=
  decide ((131071≤178344 ∧ e*(l+178344-131071)+l≤m*178344) ∧
    131071*a≤allowance l m e c d₀ ∧ (a≤170000 ∧ w≤73500) ∧ c≤e ∧
    262144*U+B*f≤262144*δ) &&
  tilt a w zCap P y 12 1 m e c U f M width weight &&
  Four.volumeTest a w zCap P y 12 1 (allowance i m e c d₀) i δ &&
  Four.volumeTest a w zCap P y 12 1 (allowance l m e c d₀) l δ

def roomFor (d₀ B j : ℕ) (width : ℕ → ℕ) (weight : ℕ → ℕ → ℕ) :=
  ∃ a w zCap P y m e c U f M δ,
    tilt a w zCap P y 12 1 m e c U f M width weight=true ∧
    Four.advantage a w zCap P y 12 1 (allowance j m e c d₀) j δ ∧
    (a ≤ 170000 ∧ w ≤ 73500) ∧ c≤e ∧ 262144*U+B*f≤262144*δ ∧ e*(j+178344-131071)≤m*178344

theorem room_sound (h : roomTest d₀ c B i l a w zCap P y m e δ f U M width weight=true)
    (hi : i≤j) (hl : j≤l) : roomFor d₀ B j width weight := by
  simp only [roomTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb,he,hs⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed 131071 l m e at h₃
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  refine ⟨a,w,zCap,P,y,m,e,c,U,f,M,δ,hm,?_,hb,he,hs,hj.fee⟩
  have hx : OnLine p q (allowance i m e c d₀) (allowance j m e c d₀) (allowance l m e c d₀) :=
    (hg.limits (OnLine.fixed p q 131071) ha hj h₃).add (OnLine.fixed p q (c*d₀))
  have hh := hx.sub hg (ha.limit.trans (Nat.le_add_right _ _))
    (hj.limit.trans (Nat.le_add_right _ _)) (h₃.limit.trans (Nat.le_add_right _ _))
  have ht {k : ℕ} (hk : k≤l) : 131071*a≤allowance k m e c d₀ :=
    hd.trans (Nat.add_le_add_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (hh.pairHi (a-10) (w-4) (zCap-1) (P-1) (a+w-y-12) 131071)
  exact hr.strict (hx.pairEq (w:=w) zCap P (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (Four.volume_sound h₁) (Four.volume_sound h₂)

set_option maxHeartbeats 70000000 in
theorem large_block (hi : 1310710≤j) (hl : j≤1382449) :
    roomFor 131071 131071 j (fun i => i) (fun _ v => v) := by
  exact room_sound (i:=1310710) (l:=1382449) (a:=150925) (w:=67731) (zCap:=18901) (P:=31910)
    (y:=20737) (m:=140334) (e:=4038) (c:=4038) (U:=9479135631927755894)
    (f:=820271189144482533) (δ:=9889268097413734861) (M:=140334) (by decide +kernel) hi hl

end Scalar7109.Window
end
end
section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Scalar7109.Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Aster71.Bevel Aster71.Bevel.Flat


open Scalar7109.Plane
theorem weighted_reject {D : Form k} {d₀ B : ℕ}
    {μ σ : IRSProfile.Index → ℕ} {width : ℕ → ℕ} {weight : ℕ → ℕ → ℕ}
    (h : Rich fam jets R H 19900000000000000) (g : Source ρ fam R E)
    (hd : Fits fam 131071) (hb : H.totalDegree=10) (hu : Raw.index H=4)
    (hp : Aster71.DoubleCut.topPair H=1) (hs : topSlope H=12)
    (hprec : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hdiv : D ∣ pderiv 3 H) (hD : d₀ ≤ altitude 131071 D)
    (hv : ∀ i, σ i < μ i → Aster71.Contact.Precision (grid ρ i) (word ρ fam i) D (σ i))
    (hw : ∀ i, σ i≤width (μ i)) (hP : ∑ i,weight (μ i) (σ i) ≤ B)
    (cert : Window.roomFor d₀ B (altitude 131071 H) width weight) : False := by
  have hd' : pderiv 3 H ≠ 0 := by
    intro hzero
    apply h.full.derivative
    rw [pderiv_map,hzero,map_zero]
  have ht : Aster71.Clipped.endWeight H = 1 := by
    have he := Four.cap_four hu
    have hh : Aster71.Clipped.endWeight H ≠ 0 := by
      rw [Aster71.Clipped.endWeight_eq]
      exact fun hh => hd' (pderiv_eq_zero_of_degreeOf_eq_zero hh)
    omega

  obtain ⟨a,w,zCap,P,y,m,e,c,U,f,M,δ,hm,hg,hc,hec,hB,hl⟩ := cert
  have ha : Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩
  obtain ⟨F,hF,hn,he⟩ := Four.tilted_separate ha (grid_inj ρ) hprec IRSProfile.card_index
    hb hu ht hp hs hw hP hm hB hg
  change F ∈ physical k a w w 131071 (Four.allowance (altitude 131071 H) m e c d₀) at hF
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb₀,hh⟩ := (physical_iff hp).mp hF
  refine (show ¬ 19900000000000000 < 18730000000000000 by decide) (regular_graph h g hb hu hc.1 hc.2 hb₀ hn ?_)
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz

  exact Four.weighted_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hprec h₂ hdiv hv hD hec hl h₁ he hh

theorem positive_common (g : Source ρ fam R E) (h : Rich fam jets R H 19900000000000000)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hd : Fits fam 131071) :
    Aster71.DoubleCut.topPair H = 1 ∧ topSlope H = 12 ∧ altitude 131071 H < 1382450 ∧
    ∃ D : Polynomial (Polynomial k), Prime D ∧ D.natDegree≠0 ∧ D∣band H 0 0 1 ∧ D∣band H 1 0 1 := by
  obtain ⟨hp,hs,hl,hc⟩ := common_factor g h hb hu hd
  refine ⟨hp,hs,hl,hc.resolve_left ?_⟩
  rintro ⟨t,ht,he,⟨a,ha⟩,⟨b,hb'⟩⟩
  have hdiv : cc t ∣ pderiv 3 H := by
    rw [separant hu hp,ha,hb',map_mul,map_mul]
    have he : up (Polynomial.C t)=cc t := Polynomial.aeval_C ..
    rw [he,mul_assoc]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_right ..)
  have hD : 131071 ≤ altitude 131071 (cc t) := by
    have hx : (0:Shape) ∈ (cc t).support := mem_support_iff.mpr (by simp [ht])
    have hh := ceiling 131071 (cc t) _ hx
    simpa [he] using hh
  choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  have hprec : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  let σ := fun i => min (μ i) (t.rootMultiplicity (grid ρ i))
  have hp₀ : ∑ i,σ i ≤ 131071 := by
    rw [←he]
    refine Aster71.Contact.roots_bound (grid_inj ρ) ht ?_
    intro i _
    exact (pow_dvd_pow _ (min_le_right _ _)).trans (Polynomial.pow_rootMultiplicity_dvd t _)
  have hv (i) (hi : σ i < μ i) :
      Aster71.Contact.Precision (grid ρ i) (word ρ fam i) (cc t) (σ i) := by
    have hx : σ i=t.rootMultiplicity (grid ρ i) := by unfold σ at *;omega
    rw [hx]
    constructor
    · rw [Aster71.Contact.tube_C,Aster71.Contact.lineX,←map_pow]
      exact map_dvd cc (Polynomial.pow_rootMultiplicity_dvd t _)
    rw [Aster71.Contact.tube_C,Aster71.Contact.lineX,←map_pow]
    intro hv
    have he := map_dvd (eval (fun _ : Coord => (0:Polynomial k))) hv
    rw [eval_C,eval_C] at he
    exact Polynomial.pow_rootMultiplicity_not_dvd ht _ he
  have hi := altitude_degree 131071 h.prime.ne_zero
  rw [hb] at hi
  exact weighted_reject h g hd hb hu hp hs hprec hdiv hD hv
    (width:=fun i => i) (weight:=fun _ v => v) (fun i => min_le_left ..) hp₀
    (Window.large_block hi (by omega))
end Scalar7109.Contact
end
end
end ScalarWeight

section ScalarValuation
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Plane
open Aster71.Contact Polynomial Finset
open scoped Classical
variable {k L : Type} [Field k] [Field L] {α : k}
local notation "R₀" => Polynomial k
local notation "B₀" => Polynomial (Polynomial k)
variable {φ : Polynomial k →+* L} {x y z : L} {a b c r : ℚ} {i j m n s t : ℕ}

structure Gauge (φ : Polynomial k →+* L) (α : k) where
  ord : L → ℚ
  mul : ∀ {x y : L}, x≠0 → y≠0 → ord (x*y) = ord x+ord y
  sub : ∀ {x y : L},x≠0 → y≠0 → x-y≠0 → min (ord x) (ord y) ≤ ord (x-y)
  base : ∀ {p : Polynomial k}, p≠0 → ord (φ p) = (rootMultiplicity α p : ℚ)

namespace Gauge

theorem exists_place (h : Function.Injective φ) (α : k) :
    ∃ A : ValuationSubring L, (∀ p, A.valuation (φ p)≤1) ∧ A.valuation (φ (localX α))<1 := by
  let I : Ideal φ.range := Ideal.span {φ.rangeRestrict (localX α)}
  have hh : I≠⊤ := by
    intro he
    have hu : IsUnit (φ.rangeRestrict (localX α)) := Ideal.span_singleton_eq_top.mp he
    obtain ⟨⟨_,p,rfl⟩,hw⟩ := hu.exists_right_inv
    have ha := congrArg Subtype.val hw
    change φ (localX α)*φ p=1 at ha
    have hb : localX α*p=1 := h (by rw [map_mul,ha,map_one])
    have := congrArg (Polynomial.eval α) hb
    simp [localX] at this
  obtain ⟨A,hA,ha⟩ := I.image_subset_nonunits_valuationSubring hh
  refine ⟨A,fun p => (A.valuation_le_one_iff _).mpr (hA ⟨p,rfl⟩),A.mem_nonunits_iff.mp ?_⟩
  exact ha ⟨φ.rangeRestrict (localX α),Ideal.subset_span (by simp),rfl⟩

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation L Γ}

theorem unit_value (hb : ∀ p,w (φ p)≤1) (hu : w (φ (localX α))<1)
    {p : Polynomial k} (hp : ¬localX α∣p) : w (φ p)=1 := by
  have hn : p.eval α ≠ 0 := fun he => hp (dvd_iff_isRoot.mpr he)
  have he : w (φ (C (p.eval α))) = 1 := by
    apply le_antisymm (hb _)
    calc
      1 = w (φ (C (p.eval α)))*w (φ (C (p.eval α)⁻¹)) := by
        rw [←map_mul,←map_mul,←map_mul,mul_inv_cancel₀ hn,map_one,map_one,map_one]
      _ ≤ _ := mul_le_of_le_one_right zero_le (hb _)
  have ht : w (φ (p-C (p.eval α))) < 1 := by
    obtain ⟨q,hq⟩ := (X_sub_C_dvd_sub_C_eval (p:=p) (a:=α))
    rw [hq,map_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le (hb q)).trans_lt hu
  apply le_antisymm (hb _)
  by_contra! hl

  have hv : w (φ p-φ (p-C (p.eval α))) < 1 :=
    (w.map_sub_le (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt hl ht)
  rw [map_sub φ,sub_sub_cancel,he] at hv
  exact lt_irrefl _ hv

theorem integer_value (hb : ∀ p,w (φ p)≤1) (hu : w (φ (localX α))<1)
    {p : Polynomial k} (hp : p≠0) :
    w (φ p) = w (φ (localX α)) ^ rootMultiplicity α p := by
  obtain ⟨q,hq⟩ := pow_rootMultiplicity_dvd p α
  have hn : ¬localX α∣q := by
    intro hd
    apply pow_rootMultiplicity_not_dvd hp α
    rw [pow_succ]
    conv => rhs;rw [hq]
    exact mul_dvd_mul dvd_rfl hd
  conv => lhs;rw [hq,map_mul,map_pow,map_mul,map_pow,unit_value hb hu hn,mul_one]
  rfl

variable {ρ : Γ}

def witness (ρ x : Γ) (a : ℚ) :=
  ∃ n : ℕ, ∃ l : ℤ, 0<n ∧ x^n=ρ^l ∧ a=(l:ℚ)/n

theorem witness.base (ρ : Γ) (n : ℕ) : witness ρ (ρ^n) (n:ℚ) :=
  ⟨1,n,by decide,by simp,by simp⟩

theorem witness.times {x y : Γ} (hn : ρ ≠ 0) (hx : witness ρ x a) (hy : witness ρ y b) :
    witness ρ (x*y) (a+b) := by
  obtain ⟨i,h,hi,hi',rfl⟩ := hx
  obtain ⟨j,l,hj,hj',rfl⟩ := hy
  refine ⟨i*j,h*j+l*i,mul_pos hi hj,?_,?_⟩
  · rw [mul_pow,pow_mul,hi',Nat.mul_comm,pow_mul,hj',zpow_add₀ hn,
      zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
  push_cast
  field_simp

theorem witness.order {x y : Γ} (hp : 0<ρ) (hn : ρ<1) (hx : witness ρ x a)
    (hy : witness ρ y b) (h : x≤y) : b≤a := by
  obtain ⟨i,m,hi,hi',rfl⟩ := hx
  obtain ⟨j,l,hj,hj',rfl⟩ := hy
  have he : ρ^(m*j:ℤ) ≤ ρ^(l*i:ℤ) := by
    rw [zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,←hi',←hj',←pow_mul,←pow_mul,Nat.mul_comm]
    exact pow_le_pow_left₀ zero_le h _
  have ho : l*(i:ℤ) ≤ m*j := (zpow_right_strictAnti₀ hp hn).le_iff_ge.mp he
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast ho)

theorem witness.uniq {x : Γ} (hp : 0<ρ) (hn : ρ<1) (hx : witness ρ x a) (hy : witness ρ x b) :
    a=b := le_antisymm (hy.order hp hn hx le_rfl) (hx.order hp hn hy le_rfl)

local notation "K₀" => FractionRing (Polynomial k)
local notation "ν" => algebraMap (Polynomial k) K₀

def placeMap (k L : Type) [Field k] [Field L] [Algebra (FractionRing (Polynomial k)) L] :
    Polynomial k →+* L := (algebraMap (FractionRing (Polynomial k)) L).comp (algebraMap (Polynomial k) (FractionRing (Polynomial k)))

variable [Algebra (FractionRing (Polynomial k)) L]
  [Algebra.IsAlgebraic (FractionRing (Polynomial k)) L]

theorem inj : Function.Injective (placeMap k L) :=
  (algebraMap K₀ L).injective.comp (IsFractionRing.injective (Polynomial k) K₀)

theorem all_values (hb : ∀ p,w (placeMap k L p)≤1) (hu : w (placeMap k L (localX α))<1)
    (hx : x ≠ 0) : ∃ a, witness (w (placeMap k L (localX α))) (w x) a := by
  obtain ⟨n,r,hn,_,hr⟩ := w.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R:=K₀) x)
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (Polynomial k) r
  have hw : w x ≠ 0 := (w.ne_zero_iff).mpr hx
  have hp : p≠0 := by
    intro he
    rw [he,map_zero,zero_div,map_zero,map_zero] at hr
    exact pow_ne_zero n hw hr
  have hq' := nonZeroDivisors.ne_zero hq
  have ht : w (placeMap k L (localX α))≠0 :=
    (w.ne_zero_iff).mpr (
      ((map_ne_zero_iff _ inj).mpr (X_sub_C_ne_zero _)))
  rw [map_div₀,map_div₀] at hr
  change w x^n = w (placeMap k L p)/w (placeMap k L q) at hr
  rw [integer_value hb hu hp,integer_value hb hu hq'] at hr
  let z : ℤ := (rootMultiplicity α p:ℤ)-rootMultiplicity α q
  refine ⟨(z:ℚ)/n,n,z,hn,?_,rfl⟩
  rwa [show z=(rootMultiplicity α p:ℤ)-rootMultiplicity α q from rfl,
    zpow_sub₀ ht,zpow_natCast,zpow_natCast]

theorem construct (k L : Type) [Field k] [Field L] [Algebra (FractionRing (Polynomial k)) L]
    [Algebra.IsAlgebraic (FractionRing (Polynomial k)) L] (α : k) :
    Nonempty (Gauge (placeMap k L) α) := by
  obtain ⟨A,hb,hu⟩ := exists_place (inj (k:=k) (L:=L)) α
  let v := A.valuation
  let ρ := v (placeMap k L (localX α))
  have hρ : 0<ρ := by
    apply lt_of_le_of_ne zero_le
    exact Ne.symm ((v.ne_zero_iff).mpr ((map_ne_zero_iff _ inj).mpr (X_sub_C_ne_zero _)))
  have hw (x : L) : ∃ a, x≠0 → witness ρ (v x) a := by
    by_cases h : x=0
    · exact ⟨0,fun he => (he h).elim⟩
    obtain ⟨a,ha⟩ := all_values hb hu h
    exact ⟨a,fun _ => ha⟩
  choose o ho using hw
  refine ⟨⟨o,?_,?_,?_⟩⟩
  · intro x y hx hy
    refine (ho _ (mul_ne_zero hx hy)).uniq hρ hu ?_
    rw [map_mul]
    exact (ho x hx).times hρ.ne' (ho y hy)
  · intro x y hx hy hz
    rcases le_total (v x) (v y) with h|h
    · exact (min_le_right ..).trans ((ho _ hz).order hρ hu (ho y hy) (v.map_sub_le h le_rfl))
    exact (min_le_left ..).trans ((ho _ hz).order hρ hu (ho x hx) (v.map_sub_le le_rfl h))
  · intro p hp
    refine (ho _ ((map_ne_zero_iff _ inj).mpr hp)).uniq hρ hu ?_
    change witness ρ (A.valuation (placeMap k L p)) (rootMultiplicity α p)
    rw [integer_value hb hu hp]
    exact witness.base _ _

end Gauge

namespace Gauge
variable (v : Gauge φ α)
def AtLeast (x : L) (a : ℚ) := x ≠ 0 → a ≤ v.ord x

theorem AtLeast.relax {v : Gauge φ α} (h : v.AtLeast x a) (ha : b ≤ a) : v.AtLeast x b :=
  fun hn => ha.trans (h hn)
theorem stop (a : ℚ) : v.AtLeast 0 a := fun h => (h rfl).elim
theorem exact_order (x : L) : v.AtLeast x (v.ord x) := fun _ => le_rfl

theorem value_one : v.ord 1=0 := by
  have h := v.mul (one_ne_zero : (1:L)≠0) one_ne_zero
  rw [one_mul] at h
  linarith

theorem value_neg (x : L) : v.ord (-x)=v.ord x := by
  by_cases hx : x=0
  · simp [hx]
  have h := v.mul (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hx)
  rw [neg_mul_neg,v.mul hx hx] at h
  linarith

theorem value_pow (hx : x≠0) (n : ℕ) : v.ord (x^n)=n*v.ord x := by
  induction n with
  | zero => simp [v.value_one]
  | succ n ih =>
    rw [pow_succ,v.mul (pow_ne_zero n hx) hx,ih]
    push_cast
    ring

theorem value_prod {ι : Type} {f : ι → L} {J : Finset ι} (h : ∏ i ∈ J,f i ≠ 0) :
    v.ord (∏ i ∈ J,f i) = ∑ i ∈ J,v.ord (f i) := by
  induction J using Finset.induction_on with
  | empty => simp [v.value_one]
  | @insert i J hi ih =>
    rw [prod_insert hi] at h ⊢
    rw [sum_insert hi,v.mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
      ih (right_ne_zero_of_mul h)]

theorem value_const (r : k) (h : r≠0) : v.ord (φ (C r))=0 := by
  rw [v.base (C_ne_zero.mpr h),rootMultiplicity_eq_zero (by simp [IsRoot,h])]
  simp

theorem value_t : v.ord (φ (localX α)) = 1 := by
  rw [localX,v.base (X_sub_C_ne_zero _),rootMultiplicity_X_sub_C_self]
  simp

theorem poly (p : Polynomial k) : v.AtLeast (φ p) 0 := by
  intro h
  have hp : p≠0 := fun he => h (by rw [he,map_zero])
  rw [v.base hp]
  positivity

theorem const (r : k) : v.AtLeast (φ (C r)) 0 := v.poly _

theorem AtLeast.mul {v : Gauge φ α} (h : v.AtLeast x a) (g : v.AtLeast y b) :
    v.AtLeast (x*y) (a+b) := by
  intro hxy
  have hx := left_ne_zero_of_mul hxy
  have hy := right_ne_zero_of_mul hxy
  rw [v.mul hx hy]
  exact add_le_add (h hx) (g hy)

theorem AtLeast.pow {v : Gauge φ α} (h : v.AtLeast x a) (n : ℕ) :
    v.AtLeast (x^n) (n*a) := by
  intro hn
  by_cases hx : x=0
  · have : n=0 := by by_contra h;exact hn (by rw [hx,zero_pow h])
    simp [this,v.value_one]
  rw [v.value_pow hx]
  exact mul_le_mul_of_nonneg_left (h hx) (by positivity)

theorem AtLeast.sub {v : Gauge φ α} (h : v.AtLeast x a) (g : v.AtLeast y a) :
    v.AtLeast (x-y) a := by
  intro hn
  by_cases hx : x=0
  · rw [hx,zero_sub,v.value_neg]
    exact g (by intro he;apply hn;rw [he,hx,sub_zero])
  by_cases hy : y=0
  · rw [hy,sub_zero];exact h hx
  exact (le_min (h hx) (g hy)).trans (v.sub hx hy hn)

theorem AtLeast.neg {v : Gauge φ α} (h : v.AtLeast x a) : v.AtLeast (-x) a :=
  fun hn => by rw [v.value_neg];exact h (neg_ne_zero.mp hn)

theorem AtLeast.add {v : Gauge φ α} (h : v.AtLeast x a) (g : v.AtLeast y a) :
    v.AtLeast (x+y) a := by simpa only [sub_neg_eq_add] using h.sub g.neg

theorem sum {ι : Type} {f : ι → L} {J : Finset ι} (h : ∀ i∈J,v.AtLeast (f i) a) :
    v.AtLeast (∑ i∈J,f i) a := by
  induction J using Finset.induction_on with
  | empty => rw [sum_empty];exact v.stop a
  | @insert i J hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem value_lt (hx : x≠0) (hy : v.AtLeast y a) (h : v.ord x < a) :
    x+y≠0 ∧ v.ord (x+y)=v.ord x := by
  have hn : x+y≠0 := by
    intro he
    have hu : x= -y := eq_neg_of_add_eq_zero_left he
    have ht := hy.neg (by rwa [←hu])
    rw [←hu] at ht;exact h.not_ge ht
  refine ⟨hn,le_antisymm ?_ (((v.exact_order x).add (hy.relax h.le)) hn)⟩
  by_contra! hh
  have hs : v.AtLeast x (min (v.ord (x+y)) a) := by
    simpa using ((v.exact_order (x+y)).relax (min_le_left _ a)).sub (hy.relax (min_le_right _ _))
  exact (lt_min hh h).not_ge (hs hx)

theorem AtLeast.unmul {v : Gauge φ α} (h : v.AtLeast (x*y) a) (hx : x≠0) :
    v.AtLeast y (a-v.ord x) := by
  intro hy
  have he := h (mul_ne_zero hx hy)
  rw [v.mul hx hy] at he
  linarith

theorem AtLeast.unmul' {v : Gauge φ α} (h : v.AtLeast (x*y) a) (hy : y≠0) :
    v.AtLeast x (a-v.ord y) := by rw [mul_comm] at h;exact h.unmul hy

theorem value_prod_list {xs : List L} (h : xs.prod≠0) :
    v.ord xs.prod=(xs.map v.ord).sum := by
  induction xs with
  | nil => simp [v.value_one]
  | cons x xs ih =>
    simp only [List.prod_cons,List.map_cons,List.sum_cons] at h ⊢
    rw [v.mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),ih (right_ne_zero_of_mul h)]

end Gauge
end Scalar7109.Plane
end
end ScalarValuation

section ScalarMass
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Plane
open Aster71.Contact Polynomial Finset
open scoped Classical
variable {k L : Type} [Field k] [Field L] {α : k}
local notation "R₀" => Polynomial k
local notation "B₀" => Polynomial (Polynomial k)
variable {φ : Polynomial k →+* L} {x y z : L} {a b c r : ℚ} {i j m n s t : ℕ}


namespace Gauge
variable (v : Gauge φ α) {f g : Polynomial L}

def clipped (b : ℚ) (x : L) := if x=0 then b else min (v.ord x) b
def level (b a : ℚ) (f : Polynomial L) := ∀ i : ℕ,v.AtLeast (f.coeff i) (a-i*b)
theorem clipped_le (b : ℚ) (x : L) : v.clipped b x ≤ b := by
  unfold clipped
  split <;> simp
theorem clipped_order (b : ℚ) (x : L) : v.AtLeast x (v.clipped b x) := by
  intro h
  rw [clipped,if_neg h]
  exact min_le_left ..

theorem forward {v : Gauge φ α} (h : v.level b a f) (x : L) :
    v.level b (a+v.clipped b x) (f*(Polynomial.X-C x)) := by
  have he := v.clipped_le b x
  intro i
  rw [mul_sub,coeff_sub,coeff_mul_C]
  apply AtLeast.sub
  · cases i with
    | zero => rw [coeff_mul_X_zero];exact v.stop _
    | succ i =>
      rw [coeff_mul_X]
      exact (h i).relax (by push_cast;linarith)
  exact ((h i).mul (v.clipped_order b x)).relax (by linarith)

theorem backward_hi {v : Gauge φ α} (h : v.level b a (f*(Polynomial.X-C x)))
    (hx : v.AtLeast x b) : v.level b (a-b) f := by
  intro i
  by_cases hi : i>f.natDegree
  · rw [coeff_eq_zero_of_natDegree_lt hi];exact v.stop _
  have main (i : ℕ) (k : ℕ) (hk : f.natDegree+1=i+k) : v.AtLeast (f.coeff i) (a-b-i*b) := by
    induction k generalizing i with
    | zero => rw [coeff_eq_zero_of_natDegree_lt (by omega)];exact v.stop _
    | succ k ih =>
      have hh := h (i+1)
      rw [mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C] at hh
      have ht := (ih (i+1) (by omega)).mul hx
      have hr := hh.add (ht.relax (by linarith))
      rw [sub_add_cancel] at hr
      exact hr.relax (by push_cast;linarith)
  exact main i (f.natDegree+1-i) (by omega)

theorem backward_lo {v : Gauge φ α} (h : v.level b a (f*(Polynomial.X-C x)))
    (hx : x≠0) (ht : v.ord x ≤ b) : v.level b (a-v.ord x) f := by
  intro i
  induction i with
  | zero =>
    have hh := h 0
    rw [mul_sub,coeff_sub,coeff_mul_X_zero,coeff_mul_C,zero_sub] at hh
    have he := hh.neg
    rw [neg_neg] at he
    exact (he.unmul' hx).relax (by linarith)
  | succ i ih =>
    have hh := h (i+1)
    rw [mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C] at hh
    have hr := (ih.relax (by push_cast;linarith : a-↑(i+1:ℕ)*b ≤ _)).sub hh
    rw [sub_sub_cancel] at hr
    exact (hr.unmul' hx).relax (by linarith)

theorem backward {v : Gauge φ α} (h : v.level b a (f*(Polynomial.X-C x))) :
    v.level b (a-v.clipped b x) f := by
  unfold clipped
  split
  next hx => exact backward_hi h (hx ▸ v.stop b)
  next hx =>
    by_cases ht : v.ord x ≤ b
    · rw [min_eq_left ht];exact backward_lo h hx ht
    rw [min_eq_right (le_of_not_ge ht)]
    exact backward_hi h (fun _ => le_of_not_ge ht)

def splitForm (x : L) (xs : List L) : Polynomial L :=
  C x * (xs.map fun y => Polynomial.X-C y).prod

theorem split_bound (hx : x≠0) (xs : List L) (b a : ℚ) :
    v.level b a (splitForm x xs) ↔ a ≤ v.ord x + (xs.map (v.clipped b)).sum := by
  induction xs generalizing a with
  | nil =>
    simp only [splitForm,List.map_nil,List.prod_nil,mul_one,List.sum_nil,add_zero]
    constructor
    · intro h
      have he := h 0
      rw [coeff_C_zero,Nat.cast_zero,zero_mul,sub_zero] at he
      exact he hx
    intro h i
    cases i with
    | zero => rw [coeff_C_zero,Nat.cast_zero,zero_mul,sub_zero]; exact fun _ => h
    | succ i => rw [coeff_C_succ];exact v.stop _
  | cons y xs ih =>
    rw [show splitForm x (y::xs)=splitForm x xs * (Polynomial.X-C y) by
      simp only [splitForm,List.map_cons,List.prod_cons];ring,
      List.map_cons,List.sum_cons]
    constructor
    · intro h
      have := (ih _).mp (backward h)
      linarith
    intro h
    have he := forward ((ih (a-v.clipped b y)).mpr (by linarith)) y
    rwa [sub_add_cancel] at he

def branch (f : Polynomial L) := f.roots.toList

theorem split_level [IsAlgClosed L] (hf : f≠0) (b a : ℚ) :
    v.level b a f ↔ a ≤ v.ord f.leadingCoeff + ((branch f).map (v.clipped b)).sum := by
  have he : f=splitForm f.leadingCoeff (branch f) := by
    have hh := (IsAlgClosed.splits f).eq_prod_roots
    rw [← Multiset.coe_toList f.roots,Multiset.map_coe,Multiset.prod_coe] at hh
    exact hh
  conv => lhs;rw [he]
  exact v.split_bound (leadingCoeff_ne_zero.mpr hf) _ _ _

variable {D F : Polynomial (Polynomial k)}

theorem vanish_level (h : vanish (localX α) s F) : v.level 1 s (F.map φ) := by
  intro i
  rw [coeff_map]
  intro hn
  have hp : F.coeff i≠0 := fun he => hn (by rw [he,map_zero])
  rw [v.base hp]
  have hx := (le_rootMultiplicity_iff hp).mpr (h i)
  have he : s ≤ rootMultiplicity α (F.coeff i)+i := by omega
  rw [mul_one]
  exact sub_le_iff_le_add.mpr (by exact_mod_cast he)

theorem level_exact (hi : Function.Injective φ) (hn : ¬vanish (localX α) (s+1) F)
    (h : v.level 1 a (F.map φ)) : a ≤ s := by
  unfold vanish at hn
  push Not at hn
  obtain ⟨i,he⟩ := hn
  have hp : F.coeff i≠0 := fun hz => he (by rw [hz];exact dvd_zero _)
  have hx := mt (le_rootMultiplicity_iff hp (a:=α)).mp he
  have ht : rootMultiplicity α (F.coeff i)+i ≤ s := by omega
  specialize h i
  rw [coeff_map] at h
  have hu := h ((map_ne_zero_iff _ hi).mpr hp)
  rw [v.base hp,mul_one] at hu
  exact (sub_le_iff_le_add.mp hu).trans (by exact_mod_cast ht)

theorem level_zero (hi : Function.Injective φ) (hD : ¬C (localX α) ∣ D) :
    v.level 0 0 (D.map φ) ∧ ∀ a, v.level 0 a (D.map φ) → a≤0 := by
  constructor
  · intro i
    rw [coeff_map,mul_zero,sub_zero]
    exact v.poly _
  rw [C_dvd_iff_dvd_coeff] at hD
  push Not at hD
  obtain ⟨i,hi'⟩ := hD
  intro a he
  have hp : D.coeff i≠0 := fun hz => hi' (by rw [hz];exact dvd_zero _)
  specialize he i
  rw [coeff_map,mul_zero,sub_zero] at he
  have hu := he ((map_ne_zero_iff _ hi).mpr hp)
  have hn : ¬IsRoot (D.coeff i) α := fun hh => hi' (dvd_iff_isRoot.mpr hh)
  rwa [v.base hp,rootMultiplicity_eq_zero hn,Nat.cast_zero] at hu

def mass (x : L) := v.clipped 1 x-v.clipped 0 x

theorem mass_zero (hx : x=0) : v.mass x=1 := by simp [mass,clipped,hx]

theorem mass_value (hx : x≠0) :
    v.mass x = min (v.ord x) 1-min (v.ord x) 0 := by simp [mass,clipped,hx]

theorem interval (x : L) : 0 ≤ v.mass x ∧ v.mass x ≤ 1 := by
  by_cases hx : x=0
  · rw [v.mass_zero hx];norm_num
  rw [v.mass_value hx]
  rcases le_total (v.ord x) 0 with h|h
  · rw [min_eq_left h,min_eq_left (h.trans zero_le_one)]
    norm_num
  rw [min_eq_right h,sub_zero]
  exact ⟨le_min h zero_le_one,min_le_right ..⟩

variable [IsAlgClosed L]

theorem split_mass (hi : Function.Injective φ) (hD : ¬C (localX α) ∣ D)
    (h : vanish (localX α) s D) (hn : ¬vanish (localX α) (s+1) D) :
    v.ord (D.map φ).leadingCoeff+((branch (D.map φ)).map (v.clipped 0)).sum=0 ∧
    ((branch (D.map φ)).map v.mass).sum=s := by
  have hne := (Polynomial.map_ne_zero_iff hi).mpr (show D≠0 from fun he => hD (he ▸ dvd_zero _))
  obtain ⟨hl,hz⟩ := v.level_zero hi hD
  have ht := v.split_level hne 0
  have he := le_antisymm (hz _ ((ht _).mpr le_rfl)) ((ht _).mp hl)
  refine ⟨he,?_⟩
  have ht' := v.split_level hne 1
  have he' := le_antisymm (v.level_exact hi hn ((ht' _).mpr le_rfl))
    ((ht' _).mp (v.vanish_level h))
  have rec' (xs : List L) : (xs.map v.mass).sum =
      (xs.map (v.clipped 1)).sum-(xs.map (v.clipped 0)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,mass];ring
  rw [rec']
  linarith

def fee (m : ℕ) (a b : ℚ) (x : L) : ℚ :=
  m*v.clipped 0 x + a*v.mass x + b*(1-v.mass x)

theorem trace_sum (xs : List L) (m : ℕ) (a b : ℚ) :
    (xs.map (v.fee m a b)).sum =
      m*(xs.map (v.clipped 0)).sum+a*(xs.map v.mass).sum +
      b*(xs.length-(xs.map v.mass).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,fee]
    push_cast
    ring

theorem lower_sum {xs : List L} {f : L → L} {g : L → ℚ}
    (hne : (xs.map f).prod≠0) (h : ∀ x∈xs,v.AtLeast (f x) (g x)) :
    (xs.map g).sum ≤ v.ord (xs.map f).prod := by
  induction xs with
  | nil => simp [v.value_one]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons] at hne ⊢
    rw [v.mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)]
    exact add_le_add (h x (by simp) (left_ne_zero_of_mul hne))
      (ih (right_ne_zero_of_mul hne) fun y hy => h y (by simp [hy]))

theorem lower_resultant (hi : Function.Injective φ) (hD : ¬C (localX α) ∣ D)
    (h : vanish (localX α) s D) (hn : ¬vanish (localX α) (s+1) D)
    (hd : F.natDegree ≤ m) (hr : resultant D F D.natDegree m ≠ 0)
    (hh : ∀ x : L,eval x (D.map φ)=0 → v.AtLeast (eval x (F.map φ)) (v.fee m a b x)) :
    a*s + b*((D.natDegree : ℚ)-s) ≤ (rootMultiplicity α (resultant D F D.natDegree m):ℚ) := by
  let G := D.map φ
  let G₀ := F.map φ
  let xs := branch G
  have hne : G≠0 := (Polynomial.map_ne_zero_iff hi).mpr (show D≠0 from fun he => hD (he ▸ dvd_zero _))
  have hg : G.natDegree = D.natDegree := natDegree_map_eq_of_injective hi _
  have hs := IsAlgClosed.splits G
  have hl : xs.length = D.natDegree := by
    rw [←hg,hs.natDegree_eq_card_roots];simp [xs,branch]
  have he : φ (resultant D F D.natDegree m)=G.leadingCoeff^m*(xs.map fun x => eval x G₀).prod := by
    rw [←resultant_map_map,←hg]
    change resultant G G₀ G.natDegree m=_
    rw [resultant_eq_prod_eval _ _ _ (by unfold G₀;rw [natDegree_map_eq_of_injective hi];exact hd) hs,
      ← Multiset.coe_toList G.roots,Multiset.map_coe,Multiset.prod_coe]
    rfl
  have hz := (map_ne_zero_iff _ hi).mpr hr
  rw [he] at hz
  have hb := v.lower_sum (g:=v.fee m a b) (right_ne_zero_of_mul hz) (fun x hx => hh x
    ((mem_roots hne).mp (by simpa [xs,branch] using hx)))
  rw [v.trace_sum,hl] at hb
  obtain ⟨ha,ha'⟩ := v.split_mass hi hD h hn
  change v.ord G.leadingCoeff+(xs.map (v.clipped 0)).sum=0 at ha
  change (xs.map v.mass).sum=_ at ha'
  rw [ha'] at hb
  rw [← v.base hr,he,v.mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz),
    v.value_pow (leadingCoeff_ne_zero.mpr hne)]
  linarith only [hb,congrArg (fun u : ℚ => (m:ℚ)*u) ha]

end Gauge
end Scalar7109.Plane
end
end ScalarMass

section ScalarEquations
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Scalar7109.Plane
open Aster71 Aster71.Contact MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {a b c d e h i j l m n p q r s u v w z L δ : ℕ}
local notation "R₀" => Polynomial k
local notation "B₀" => Polynomial (Polynomial k)
local notation "Coord" => Fin 4
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "C₂" => Polynomial.C (R:=Polynomial k)
local notation "X₂" => Polynomial.X (R:=Polynomial k)
variable {f g : Polynomial (Polynomial k)} {F G H : Form k} {α β : k} {x : Shape}

namespace Shift
variable [CharP k 2130706433]
theorem edge_var (α β : k) (i : Coord) :
    2*(lineX α*tube α β (pderiv 2 (xx i)) + 3*tube α β (pderiv 3 (xx i))) =
      pderiv 2 (tube α β (xx i)) - lineX α*pderiv 1 (tube α β (xx i)) := by
  have h₂ (j : Coord) : pderiv j (2:Form k)=0 := by rw [←map_ofNat cc,pderiv_C]
  have h₆ (j : Coord) : pderiv j (6:Form k)=0 := by rw [←map_ofNat cc,pderiv_C]
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,h₂,h₆] <;> ring

theorem edge (α β : k) (F : Form k) :
    2*(lineX α*tube α β (pderiv 2 F) + 3*tube α β (pderiv 3 F)) =
      pderiv 2 (tube α β F) - lineX α*pderiv 1 (tube α β F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    linear_combination hf + hg
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    linear_combination tube α β (xx i)*hf + tube α β F*edge_var α β i

theorem small {R : Type} [CommRing R] (φ : R₀ →+* R) {n : ℕ} (hn : ¬2130706433∣n) :
    IsUnit (n:R) := by
  have hh : (n:k) ≠ 0 := (CharP.cast_eq_zero_iff k 2130706433 n).not.mpr hn
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)

def M (α : k) (F : Form k) := lineX α*pderiv 1 F + 2*pderiv 2 F
def N (α : k) (F : Form k) := lineX α*pderiv 2 F + 3*pderiv 3 F

theorem edge_step (h : lineX α^j ∣ tube α β F) :
    lineX α^j ∣ tube α β (N α F) := by
  rw [N,map_add,map_mul,map_mul,show tube α β (lineX α) = lineX α from tube_C α β _,map_ofNat]
  have he : lineX α^j ∣ 2*(lineX α*tube α β (pderiv 2 F)+3*tube α β (pderiv 3 F)) := by
    rw [edge]
    exact dvd_sub (partial_local _ h) (dvd_mul_of_dvd_right (partial_local _ h) _)
  have h₂ : IsUnit (2:Form k) := by simpa using (small cc (n:=2) (by decide))
  obtain ⟨q,hq⟩ := h₂.exists_left_inv
  have ht := dvd_mul_of_dvd_right he q
  rwa [←mul_assoc,hq,one_mul] at ht

theorem projection {d e m : ℕ} (he : ¬2130706433∣e)
    (hh : lineX α^j ∣ tube α β F)
    (hi : C₂ (localX α)^d*flatAt (tube α β F) =
      (e:B₀)*(C₂ (localX α)^m*scaleAt α f)) :
    vanish (localX α) (d+j-m) f := by
  have ht := mul_dvd_mul (dvd_refl (C₂ (localX α)^d)) (flat_order hh)
  rw [←pow_add,hi] at ht
  obtain ⟨q,hq⟩ := (small C₂ he).exists_left_inv
  have hm := dvd_mul_of_dvd_right ht q
  rw [←mul_assoc,hq,one_mul] at hm
  apply scaled_order
  by_cases hl : d+j≤m
  · rw [Nat.sub_eq_zero_of_le hl,pow_zero];exact one_dvd _
  rw [←Nat.add_sub_of_le (by omega : m≤d+j),pow_add] at hm
  exact (mul_dvd_mul_iff_left (pow_ne_zero m (Polynomial.C_ne_zero.mpr
    (Polynomial.X_sub_C_ne_zero α)))).mp hm

end Shift

structure Packet (R : Type) where
  f0 : R
  f1 : R
  f2 : R
  f3 : R
  f4 : R
  g0 : R
  g1 : R
  g2 : R
  a : R
  b : R

def sample (H : Form k) (β : k) : Packet B₀ :=
  ⟨Polynomial.taylor (Polynomial.C β) (band H 0 0 0),
   Polynomial.taylor (Polynomial.C β) (band H 1 0 0),
   Polynomial.taylor (Polynomial.C β) (band H 2 0 0),
   Polynomial.taylor (Polynomial.C β) (band H 3 0 0),
   Polynomial.taylor (Polynomial.C β) (band H 4 0 0),
   Polynomial.taylor (Polynomial.C β) (band H 0 1 0),
   Polynomial.taylor (Polynomial.C β) (band H 1 1 0),
   Polynomial.taylor (Polynomial.C β) (band H 2 1 0),
   Polynomial.taylor (Polynomial.C β) (band H 0 0 1),
   Polynomial.taylor (Polynomial.C β) (band H 1 0 1)⟩

namespace Packet
variable {R : Type} [CommRing R]
def T0 (P : Packet R) (u x : R) := u^4* P.f0+u^3*x* P.f1+u^2*x^2* P.f2+u*x^3* P.f3+x^4* P.f4
def T1 (P : Packet R) (u x : R) := u^3* P.f1+2*u^2*x* P.f2+3*u*x^2* P.f3+4*x^3* P.f4+2*u^2* P.g0+2*u*x* P.g1+2*x^2* P.g2
def T2 (P : Packet R) (u x : R) := u^2* P.f2+3*u*x* P.f3+6*x^2* P.f4+2*u* P.g1+4*x* P.g2
def T3 (P : Packet R) (u x : R) := u* P.f3+4*x* P.f4+2* P.g2
def T4 (P : Packet R) (u x : R) := P.f4
def U0 (P : Packet R) (u x : R) := u^2* P.g0+u*x* P.g1+x^2* P.g2
def U1 (P : Packet R) (u x : R) := u* P.g1+2*x* P.g2+3* P.b
def U2 (P : Packet R) (u x : R) := P.g2

end Packet

structure Constraints (α : k) (j : ℕ) (P : Packet B₀) : Prop where
  hT0 : vanish (localX α) (j+4) (P.T0 (C₂ (localX α)) X₂)
  hT1 : vanish (localX α) (j+2) (P.T1 (C₂ (localX α)) X₂)
  hT2 : vanish (localX α) (j) (P.T2 (C₂ (localX α)) X₂)
  hT3 : vanish (localX α) (j-2) (P.T3 (C₂ (localX α)) X₂)
  hT4 : vanish (localX α) (j-4) (P.T4 (C₂ (localX α)) X₂)
  hU0 : vanish (localX α) (j) (P.U0 (C₂ (localX α)) X₂)
  hU1 : vanish (localX α) (j-1) (P.U1 (C₂ (localX α)) X₂)
  hU2 : vanish (localX α) (j-3) (P.U2 (C₂ (localX α)) X₂)

  hb : vanish (localX α) (j-2) P.b

namespace Shift
variable [CharP k 2130706433]

theorem diff_nat (i : Coord) (n : ℕ) : pderiv i (n:Form k) = 0 := by
  rw [←map_natCast cc,pderiv_C]

theorem flat_y (α β : k) : flatAt (tube α β (xx 1)) = X₂ := by simp [tube_X,flatAt]
theorem flat_z (α β : k) : flatAt (tube α β (xx 2)) = 0 := by simp [tube_X,flatAt]
theorem flat_w (α β : k) : flatAt (tube α β (xx 3)) = 0 := by simp [tube_X,flatAt]
theorem flat_u (α β : k) : flatAt (tube α β (lineX α)) = C₂ (localX α) := by
  simp [lineX,flatAt,Polynomial.algebraMap_eq]
theorem scale_x (α : k) : scaleAt α X₂ = C₂ (localX α)*X₂ := Polynomial.aeval_X _
theorem scale_u (α : k) : scaleAt α (C₂ (localX α))=C₂ (localX α) := Polynomial.aeval_C ..

def JT0 (α : k) (H : Form k) : Form k :=
  1*up (band H 0 0 0) +
  1*up (band H 1 0 0)*xx 1 +
  1*up (band H 2 0 0)*xx 1^2 +
  1*up (band H 3 0 0)*xx 1^3 +
  1*up (band H 4 0 0)*xx 1^4 +
  1*up (band H 0 1 0)*xx 2 +
  1*up (band H 1 1 0)*xx 1*xx 2 +
  1*up (band H 2 1 0)*xx 1^2*xx 2 +
  1*up (band H 0 0 1)*xx 3 +
  1*up (band H 1 0 1)*xx 1*xx 3

theorem init (α : k) (hu : Raw.index H=4) (hp : DoubleCut.topPair H=1) : JT0 α H=H := by
  conv => rhs; rw [expansion hu hp]
  simp [JT0]

theorem projT0 (h : lineX α^j ∣ tube α β (JT0 α H)) :
    vanish (localX α) (4+j-0) ((sample H β).T0 (C₂ (localX α)) X₂) := by
  apply projection (e:=1) (by decide) h
  simp only [JT0,map_add,map_mul,map_pow,map_one,map_ofNat,
    flat_y,flat_z,flat_w,flat_u,flat_up,Packet.T0,sample,scale_u,scale_x]
  norm_num
  <;> ring

def JT1 (α : k) (H : Form k) : Form k :=
  1*up (band H 1 0 0)*(lineX α) +
  2*up (band H 2 0 0)*(lineX α)*xx 1 +
  3*up (band H 3 0 0)*(lineX α)*xx 1^2 +
  4*up (band H 4 0 0)*(lineX α)*xx 1^3 +
  2*up (band H 0 1 0) +
  1*up (band H 1 1 0)*(lineX α)*xx 2 +
  2*up (band H 1 1 0)*xx 1 +
  2*up (band H 2 1 0)*(lineX α)*xx 1*xx 2 +
  2*up (band H 2 1 0)*xx 1^2 +
  1*up (band H 1 0 1)*(lineX α)*xx 3

theorem stepT1 (α : k) (H : Form k) : M α (JT0 α H)=JT1 α H := by
  simp [M,JT0,JT1,partial_up 1 (by decide),partial_up 2 (by decide),
    partial_up 3 (by decide),pderiv_X,pderiv_pow,lineX,
    show ∀ i : Coord, pderiv i (2:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 2,
    show ∀ i : Coord, pderiv i (3:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 3,
    show ∀ i : Coord, pderiv i (4:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 4,
    show ∀ i : Coord, pderiv i (6:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 6,
    show ∀ i : Coord, pderiv i (8:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 8,
    show ∀ i : Coord, pderiv i (12:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 12,
    show ∀ i : Coord, pderiv i (24:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 24,
    pderiv_mul] <;> ring

theorem projT1 (h : lineX α^j ∣ tube α β (JT1 α H)) :
    vanish (localX α) (2+j-0) ((sample H β).T1 (C₂ (localX α)) X₂) := by
  apply projection (e:=1) (by decide) h
  simp only [JT1,map_add,map_mul,map_pow,map_one,map_ofNat,
    flat_y,flat_z,flat_w,flat_u,flat_up,Packet.T1,sample,scale_u,scale_x]
  norm_num
  <;> ring

def JT2 (α : k) (H : Form k) : Form k :=
  2*up (band H 2 0 0)*(lineX α)^2 +
  6*up (band H 3 0 0)*(lineX α)^2*xx 1 +
  12*up (band H 4 0 0)*(lineX α)^2*xx 1^2 +
  4*up (band H 1 1 0)*(lineX α) +
  2*up (band H 2 1 0)*(lineX α)^2*xx 2 +
  8*up (band H 2 1 0)*(lineX α)*xx 1

theorem stepT2 (α : k) (H : Form k) : M α (JT1 α H)=JT2 α H := by
  simp [M,JT1,JT2,partial_up 1 (by decide),partial_up 2 (by decide),
    partial_up 3 (by decide),pderiv_X,pderiv_pow,lineX,
    show ∀ i : Coord, pderiv i (2:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 2,
    show ∀ i : Coord, pderiv i (3:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 3,
    show ∀ i : Coord, pderiv i (4:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 4,
    show ∀ i : Coord, pderiv i (6:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 6,
    show ∀ i : Coord, pderiv i (8:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 8,
    show ∀ i : Coord, pderiv i (12:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 12,
    show ∀ i : Coord, pderiv i (24:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 24,
    pderiv_mul] <;> ring

theorem projT2 (h : lineX α^j ∣ tube α β (JT2 α H)) :
    vanish (localX α) (0+j-0) ((sample H β).T2 (C₂ (localX α)) X₂) := by
  apply projection (e:=2) (by decide) h
  simp only [JT2,map_add,map_mul,map_pow,map_one,map_ofNat,
    flat_y,flat_z,flat_w,flat_u,flat_up,Packet.T2,sample,scale_u,scale_x]
  norm_num
  <;> ring

def JT3 (α : k) (H : Form k) : Form k :=
  6*up (band H 3 0 0)*(lineX α)^3 +
  24*up (band H 4 0 0)*(lineX α)^3*xx 1 +
  12*up (band H 2 1 0)*(lineX α)^2

theorem stepT3 (α : k) (H : Form k) : M α (JT2 α H)=JT3 α H := by
  simp [M,JT2,JT3,partial_up 1 (by decide),partial_up 2 (by decide),
    partial_up 3 (by decide),pderiv_X,pderiv_pow,lineX,
    show ∀ i : Coord, pderiv i (2:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 2,
    show ∀ i : Coord, pderiv i (3:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 3,
    show ∀ i : Coord, pderiv i (4:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 4,
    show ∀ i : Coord, pderiv i (6:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 6,
    show ∀ i : Coord, pderiv i (8:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 8,
    show ∀ i : Coord, pderiv i (12:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 12,
    show ∀ i : Coord, pderiv i (24:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 24,
    pderiv_mul] <;> ring

theorem projT3 (h : lineX α^j ∣ tube α β (JT3 α H)) :
    vanish (localX α) (0+j-2) ((sample H β).T3 (C₂ (localX α)) X₂) := by
  apply projection (e:=6) (by decide) h
  simp only [JT3,map_add,map_mul,map_pow,map_one,map_ofNat,
    flat_y,flat_z,flat_w,flat_u,flat_up,Packet.T3,sample,scale_u,scale_x]
  norm_num
  <;> ring

def JT4 (α : k) (H : Form k) : Form k :=
  24*up (band H 4 0 0)*(lineX α)^4

theorem stepT4 (α : k) (H : Form k) : M α (JT3 α H)=JT4 α H := by
  simp [M,JT3,JT4,partial_up 1 (by decide),partial_up 2 (by decide),
    partial_up 3 (by decide),pderiv_X,pderiv_pow,lineX,
    show ∀ i : Coord, pderiv i (2:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 2,
    show ∀ i : Coord, pderiv i (3:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 3,
    show ∀ i : Coord, pderiv i (4:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 4,
    show ∀ i : Coord, pderiv i (6:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 6,
    show ∀ i : Coord, pderiv i (8:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 8,
    show ∀ i : Coord, pderiv i (12:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 12,
    show ∀ i : Coord, pderiv i (24:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 24,
    pderiv_mul] <;> ring

theorem projT4 (h : lineX α^j ∣ tube α β (JT4 α H)) :
    vanish (localX α) (0+j-4) ((sample H β).T4 (C₂ (localX α)) X₂) := by
  apply projection (e:=24) (by decide) h
  simp only [JT4,map_add,map_mul,map_pow,map_one,map_ofNat,
    flat_y,flat_z,flat_w,flat_u,flat_up,Packet.T4,sample,scale_u,scale_x]
  norm_num
  <;> ring

def JU0 (α : k) (H : Form k) : Form k :=
  1*up (band H 0 1 0)*(lineX α) +
  1*up (band H 1 1 0)*(lineX α)*xx 1 +
  1*up (band H 2 1 0)*(lineX α)*xx 1^2 +
  3*up (band H 0 0 1) +
  3*up (band H 1 0 1)*xx 1

theorem stepU0 (α : k) (H : Form k) : N α (JT0 α H)=JU0 α H := by
  simp [N,JT0,JU0,partial_up 1 (by decide),partial_up 2 (by decide),
    partial_up 3 (by decide),pderiv_X,pderiv_pow,lineX,
    show ∀ i : Coord, pderiv i (2:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 2,
    show ∀ i : Coord, pderiv i (3:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 3,
    show ∀ i : Coord, pderiv i (4:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 4,
    show ∀ i : Coord, pderiv i (6:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 6,
    show ∀ i : Coord, pderiv i (8:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 8,
    show ∀ i : Coord, pderiv i (12:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 12,
    show ∀ i : Coord, pderiv i (24:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 24,
    pderiv_mul] <;> ring

theorem projU0 (h : lineX α^j ∣ tube α β (JU0 α H)) :
    vanish (localX α) (1+j-0) (((sample H β).U0 (C₂ (localX α)) X₂)+3*(C₂ (localX α)*(sample H β).a+X₂*(sample H β).b)) := by
  apply projection (e:=1) (by decide) h
  simp only [JU0,map_add,map_mul,map_pow,map_one,map_ofNat,
    flat_y,flat_z,flat_w,flat_u,flat_up,Packet.U0,sample,scale_u,scale_x]
  norm_num
  <;> ring

def JU1 (α : k) (H : Form k) : Form k :=
  1*up (band H 1 1 0)*(lineX α)^2 +
  2*up (band H 2 1 0)*(lineX α)^2*xx 1 +
  3*up (band H 1 0 1)*(lineX α)

theorem stepU1 (α : k) (H : Form k) : N α (JT1 α H)=JU1 α H := by
  simp [N,JT1,JU1,partial_up 1 (by decide),partial_up 2 (by decide),
    partial_up 3 (by decide),pderiv_X,pderiv_pow,lineX,
    show ∀ i : Coord, pderiv i (2:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 2,
    show ∀ i : Coord, pderiv i (3:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 3,
    show ∀ i : Coord, pderiv i (4:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 4,
    show ∀ i : Coord, pderiv i (6:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 6,
    show ∀ i : Coord, pderiv i (8:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 8,
    show ∀ i : Coord, pderiv i (12:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 12,
    show ∀ i : Coord, pderiv i (24:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 24,
    pderiv_mul] <;> ring

theorem projU1 (h : lineX α^j ∣ tube α β (JU1 α H)) :
    vanish (localX α) (0+j-1) ((sample H β).U1 (C₂ (localX α)) X₂) := by
  apply projection (e:=1) (by decide) h
  simp only [JU1,map_add,map_mul,map_pow,map_one,map_ofNat,
    flat_y,flat_z,flat_w,flat_u,flat_up,Packet.U1,sample,scale_u,scale_x]
  norm_num
  <;> ring

def JU2 (α : k) (H : Form k) : Form k :=
  2*up (band H 2 1 0)*(lineX α)^3

theorem stepU2 (α : k) (H : Form k) : N α (JT2 α H)=JU2 α H := by
  simp [N,JT2,JU2,partial_up 1 (by decide),partial_up 2 (by decide),
    partial_up 3 (by decide),pderiv_X,pderiv_pow,lineX,
    show ∀ i : Coord, pderiv i (2:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 2,
    show ∀ i : Coord, pderiv i (3:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 3,
    show ∀ i : Coord, pderiv i (4:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 4,
    show ∀ i : Coord, pderiv i (6:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 6,
    show ∀ i : Coord, pderiv i (8:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 8,
    show ∀ i : Coord, pderiv i (12:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 12,
    show ∀ i : Coord, pderiv i (24:Form k)=0 from fun i => by simpa using diff_nat (k:=k) i 24,
    pderiv_mul] <;> ring

theorem projU2 (h : lineX α^j ∣ tube α β (JU2 α H)) :
    vanish (localX α) (0+j-3) ((sample H β).U2 (C₂ (localX α)) X₂) := by
  apply projection (e:=2) (by decide) h
  simp only [JU2,map_add,map_mul,map_pow,map_one,map_ofNat,
    flat_y,flat_z,flat_w,flat_u,flat_up,Packet.U2,sample,scale_u,scale_x]
  norm_num
  <;> ring



end Shift

open Polynomial
namespace vanish
variable {t : Polynomial k}

theorem relax (h : vanish t j f) (hm : m≤j) : vanish t m f :=
  fun i => (pow_dvd_pow _ (by omega : m-i≤j-i)).trans (h i)

theorem add (h : vanish t j f) (hg : vanish t j g) : vanish t j (f+g) := by
  intro i;rw [Polynomial.coeff_add];exact dvd_add (h i) (hg i)
theorem sub (h : vanish t j f) (hg : vanish t j g) : vanish t j (f-g) := by
  intro i;rw [Polynomial.coeff_sub];exact dvd_sub (h i) (hg i)
theorem scale (h : vanish t j f) (r : ℕ) : vanish t j ((r:B₀)*f) := by
  intro i;rw [←map_natCast C₂,Polynomial.coeff_C_mul];exact dvd_mul_of_dvd_right (h i) _
theorem raiseU (h : vanish t j f) (r : ℕ) : vanish t (j+r) (C₂ t^r*f) := by
  intro i
  rw [←map_pow,Polynomial.coeff_C_mul]
  refine (pow_dvd_pow t (by omega : j+r-i≤r+(j-i))).trans ?_
  rw [pow_add];exact mul_dvd_mul dvd_rfl (h i)
theorem raiseX (h : vanish t j f) (r : ℕ) : vanish t (j+r) (X₂^r*f) := by
  intro i
  rw [mul_comm,coeff_mul_X_pow']
  split
  next he => rw [show j+r-i=j-(i-r) by omega];exact h _
  exact dvd_zero _
theorem bump (h : vanish t j f) (r a b : ℕ) :
    vanish t (j+b+a) ((r:B₀)*(C₂ t^a*(X₂^b*f))) := ((h.raiseX b).raiseU a).scale r
theorem cancel (ht : t≠0) (h : vanish t j (C₂ t^r*f)) : vanish t (j-r) f := by
  intro i
  by_cases hl : j-i≤r
  · rw [Nat.sub_eq_zero_of_le (by omega : j-r≤ i),pow_zero];exact one_dvd _
  have he := h i
  rw [←map_pow,Polynomial.coeff_C_mul,show j-i=r+(j-r-i) by omega,pow_add] at he
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ ht)).mp he

end vanish
open Shift

theorem constraints [CharP k 2130706433] (hu : Raw.index H=4) (hp : DoubleCut.topPair H=1)
    (hh : Precision α β H j) : Constraints α j (sample H β) := by
  have hT0 : lineX α^j ∣ tube α β (JT0 α H) := by rw [init α hu hp];exact hh.divides
  have hT1 : lineX α^j ∣ tube α β (JT1 α H) := by
    rw [←stepT1];exact along_sideways hT0
  have hT2 : lineX α^j ∣ tube α β (JT2 α H) := by
    rw [←stepT2];exact along_sideways hT1
  have hT3 : lineX α^j ∣ tube α β (JT3 α H) := by
    rw [←stepT3];exact along_sideways hT2
  have hT4 : lineX α^j ∣ tube α β (JT4 α H) := by
    rw [←stepT4];exact along_sideways hT3
  have hU0 : lineX α^j ∣ tube α β (JU0 α H) := by
    rw [←stepU0];exact edge_step hT0
  have hU1 : lineX α^j ∣ tube α β (JU1 α H) := by
    rw [←stepU1];exact edge_step hT1
  have hU2 : lineX α^j ∣ tube α β (JU2 α H) := by
    rw [←stepU2];exact edge_step hT2

  have ha := data hu hp hh
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,ha.2.1⟩
  · exact (projT0 hT0).relax (by omega)
  · exact (projT1 hT1).relax (by omega)
  · exact (projT2 hT2).relax (by omega)
  · exact (projT3 hT3).relax (by omega)
  · exact (projT4 hT4).relax (by omega)
  · have hx : vanish (localX α) j ((3:B₀)*(C₂ (localX α)*(sample H β).a+X₂*(sample H β).b)) :=
      by simpa only [Nat.cast_ofNat,sample] using (vanish.scale ha.2.2 3)
    simpa only [add_sub_cancel_right] using
      (((projU0 hU0).relax (by omega : j≤1+j-0)).sub hx)
  · exact (projU1 hU1).relax (by omega)
  exact (projU2 hU2).relax (by omega)

namespace Constraints
variable {P : Packet (Polynomial (Polynomial k))}
local notation "t₀" => localX α
local notation "U" => C₂ t₀

theorem ord_g2 (h : Constraints α j P) : vanish t₀ (j-3) P.g2 := by
  exact h.hU2

theorem ord_g1 (h : Constraints α j P) : vanish t₀ (j-3) P.g1 := by
  have hz : vanish t₀ (j-2) (U^1* P.g1) := by
    have he := h.hU1.relax (by omega : j-2≤_)
    have he := he.sub ((h.ord_g2.bump 2 0 1).relax (by omega))
    have he := he.sub ((h.hb.bump 3 0 0).relax (by omega))
    convert he using 1
    unfold Packet.U1
    ring
  exact (vanish.cancel (Polynomial.X_sub_C_ne_zero α) hz).relax (by omega)

theorem ord_g0 (h : Constraints α j P) : vanish t₀ (j-3) P.g0 := by
  have hz : vanish t₀ (j-1) (U^2* P.g0) := by
    have he := h.hU0.relax (by omega : j-1≤_)
    have he := he.sub ((h.ord_g1.bump 1 1 1).relax (by omega))
    have he := he.sub ((h.ord_g2.bump 1 0 2).relax (by omega))
    convert he using 1
    unfold Packet.U0
    ring
  exact (vanish.cancel (Polynomial.X_sub_C_ne_zero α) hz).relax (by omega)

theorem ord_f4 (h : Constraints α j P) : vanish t₀ (j-4) P.f4 := by
  exact h.hT4

theorem ord_f3 (h : Constraints α j P) : vanish t₀ (j-4) P.f3 := by
  have hz : vanish t₀ (j-3) (U^1* P.f3) := by
    have he := h.hT3.relax (by omega : j-3≤_)
    have he := he.sub ((h.ord_f4.bump 4 0 1).relax (by omega))
    have he := he.sub ((h.ord_g2.bump 2 0 0).relax (by omega))
    convert he using 1
    unfold Packet.T3
    ring
  exact (vanish.cancel (Polynomial.X_sub_C_ne_zero α) hz).relax (by omega)

theorem ord_f2 (h : Constraints α j P) : vanish t₀ (j-4) P.f2 := by
  have hz : vanish t₀ (j-2) (U^2* P.f2) := by
    have he := h.hT2.relax (by omega : j-2≤_)
    have he := he.sub ((h.ord_f3.bump 3 1 1).relax (by omega))
    have he := he.sub ((h.ord_f4.bump 6 0 2).relax (by omega))
    have he := he.sub ((h.ord_g1.bump 2 1 0).relax (by omega))
    have he := he.sub ((h.ord_g2.bump 4 0 1).relax (by omega))
    convert he using 1
    unfold Packet.T2
    ring
  exact (vanish.cancel (Polynomial.X_sub_C_ne_zero α) hz).relax (by omega)

theorem ord_f1 (h : Constraints α j P) : vanish t₀ (j-4) P.f1 := by
  have hz : vanish t₀ (j-1) (U^3* P.f1) := by
    have he := h.hT1.relax (by omega : j-1≤_)
    have he := he.sub ((h.ord_f2.bump 2 2 1).relax (by omega))
    have he := he.sub ((h.ord_f3.bump 3 1 2).relax (by omega))
    have he := he.sub ((h.ord_f4.bump 4 0 3).relax (by omega))
    have he := he.sub ((h.ord_g0.bump 2 2 0).relax (by omega))
    have he := he.sub ((h.ord_g1.bump 2 1 1).relax (by omega))
    have he := he.sub ((h.ord_g2.bump 2 0 2).relax (by omega))
    convert he using 1
    unfold Packet.T1
    ring
  exact (vanish.cancel (Polynomial.X_sub_C_ne_zero α) hz).relax (by omega)

theorem ord_f0 (h : Constraints α j P) : vanish t₀ (j-4) P.f0 := by
  have hz : vanish t₀ (j-0) (U^4* P.f0) := by
    have he := h.hT0.relax (by omega : j-0≤_)
    have he := he.sub ((h.ord_f1.bump 1 3 1).relax (by omega))
    have he := he.sub ((h.ord_f2.bump 1 2 2).relax (by omega))
    have he := he.sub ((h.ord_f3.bump 1 1 3).relax (by omega))
    have he := he.sub ((h.ord_f4.bump 1 0 4).relax (by omega))
    convert he using 1
    unfold Packet.T0
    ring
  exact (vanish.cancel (Polynomial.X_sub_C_ne_zero α) hz).relax (by omega)

end Constraints
end Scalar7109.Plane
end
end ScalarEquations

section ScalarTop
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Plane
open Aster71 Aster71.Contact Polynomial Finset
open scoped Classical
variable {k : Type} [Field k] {α β : k}
local notation "R₀" => Polynomial k
local notation "B₀" => Polynomial (Polynomial k)
variable {P : Packet (Polynomial (Polynomial k))}
variable {t : Polynomial k} {f g D : Polynomial (Polynomial k)}
variable {H : Form k} {j i l m n r s d ϵ : ℕ}
local notation "t₀" => localX α
local notation "U" => C (localX α)
local notation "x₀" => Polynomial.X (R:=Polynomial k)

def Prefix (t : R₀) (m n : ℕ) (f : B₀) := ∀ i : ℕ,i<n → t^m ∣ f.coeff i

namespace Prefix

theorem of_full (h : C t ^ m ∣ f) : Prefix t m n f := by
  rw [←map_pow,C_dvd_iff_dvd_coeff] at h
  exact fun i _ => h i

theorem full (h : Prefix t m n f) (hf : f.natDegree<n) : C t^m ∣ f := by
  rw [←map_pow,C_dvd_iff_dvd_coeff]
  intro i
  by_cases hi : i<n
  · exact h _ hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact dvd_zero _

theorem of_order (h : vanish t j f) (hl : n+m ≤ j+1) : Prefix t m n f :=
  fun i hi => (pow_dvd_pow t (by omega : m≤j-i)).trans (h i)

theorem sub (h : Prefix t m n f) (hg : Prefix t m n g) : Prefix t m n (f-g) := by
  intro i hi; rw [coeff_sub];exact dvd_sub (h _ hi) (hg _ hi)

theorem drop_x (h : Prefix t m (n+r) (x₀^r*f)) : Prefix t m n f := by
  intro i hi
  have he := h (i+r) (by omega)
  rwa [mul_comm,coeff_mul_X_pow] at he

theorem drop_scalar {a : B₀} (h : Prefix t m n (a*f)) (ha : IsUnit a) (hn : a.natDegree=0) :
    Prefix t m n f := by
  obtain ⟨p,hp⟩ := ha.exists_left_inv
  have ha₀ : a=C (a.coeff 0) := eq_C_of_natDegree_eq_zero hn
  rw [ha₀] at h hp
  have he := congrArg (fun q : B₀ => q.coeff 0) hp
  simp [coeff_mul_C] at he
  intro i hi
  have hz := h _ hi
  rw [coeff_C_mul] at hz
  have hx := dvd_mul_of_dvd_right hz (p.coeff 0)
  rwa [←mul_assoc,he,one_mul] at hx

end Prefix
namespace Packet
variable {R : Type} [CommRing R]
def F (P : Packet R) (u x : R) := u* P.f3+x* P.f4
def G (P : Packet R) (x : R) := P.g2+x* P.f4
end Packet

namespace Constraints
variable [CharP k 2130706433]

theorem second_f (h : Constraints α j P) (hj : 6≤j)
    (hf : (P.F U x₀).natDegree≤5) : U^2 ∣ P.F U x₀ := by
  have hh : Prefix t₀ 2 (6+3) (x₀^3* P.F U x₀) := by
    have ha : Prefix t₀ 2 (6+3) (U^2*(U^2* P.f0+U*x₀* P.f1+x₀^2* P.f2)) :=
      Prefix.of_full (dvd_mul_right _ _)
    have hb := (Prefix.of_order h.hT0 (by omega : 6+3+2≤j+4+1)).sub ha
    convert hb using 1
    unfold Packet.T0 Packet.F
    ring
  exact hh.drop_x.full (by omega)

theorem first_f (h : Constraints α j P) (hj : 6≤j)
    (hf : (P.F U x₀).natDegree≤5) : U ∣ P.f4 := by
  have hw := (dvd_pow_self U (by decide : (2:ℕ)≠0)).trans (h.second_f hj hf)
  have hz : U ∣ x₀* P.f4 := (dvd_add_right (dvd_mul_right U P.f3)).mp hw
  rw [C_dvd_iff_dvd_coeff] at hz ⊢
  intro i
  simpa only [mul_comm x₀,coeff_mul_X] using hz (i+1)

theorem second_g_prefix (h : Constraints α j P) (hj : 6≤j) :
    Prefix t₀ 2 (j-2) (P.G x₀) := by
  have hh : Prefix t₀ 2 ((j-2)+2) ((2:B₀)*(x₀^2* P.G x₀)) := by
    have ha : Prefix t₀ 2 ((j-2)+2) (U^2*(U* P.f1+x₀* P.f2+2* P.g0)) :=
      Prefix.of_full (dvd_mul_right _ _)
    have hb := Prefix.of_order h.hT1 (by omega : j-2+2+2≤j+2+1)
    have hc := Prefix.of_order (h.hT2.raiseX 1) (by omega : j-2+2+2≤j+1+1)
    convert (ha.sub hb).sub (show Prefix t₀ 2 (j-2+2) (0-x₀^1* P.T2 U x₀) from
      (Prefix.of_full (dvd_zero _)).sub hc) using 1
    unfold Packet.T1 Packet.T2 Packet.G
    ring
  have hu : IsUnit (2:B₀) := by simpa using Shift.small (k:=k) C (n:=2) (by decide)
  have hn : (2:B₀).natDegree=0 := by rw [←map_ofNat (Polynomial.C (R:=R₀)),natDegree_C]
  exact (hh.drop_scalar hu hn).drop_x


theorem first_g (h : Constraints α j P) (hj : 6≤j)
    (hf : (P.F U x₀).natDegree≤5) (hg : P.g2.natDegree≤5) : U ∣ P.g2 := by
  have hh : Prefix t₀ 1 (6+2) ((2:B₀)*(x₀^2* P.g2)) := by
    have ha : Prefix t₀ 1 (6+2) (U*(U^2* P.f1+2*U*x₀* P.f2+3*x₀^2* P.f3+2*U* P.g0+2*x₀* P.g1)) :=
      Prefix.of_full (by rw [pow_one];exact dvd_mul_right _ _)
    have hc : Prefix t₀ 1 (6+2) (4*x₀^3* P.f4) :=
      Prefix.of_full (by rw [pow_one];exact dvd_mul_of_dvd_right (h.first_f hj hf) _)
    have hb := Prefix.of_order h.hT1 (by omega : 6+2+1≤j+2+1)
    convert (hb.sub ha).sub hc using 1
    unfold Packet.T1
    ring
  have hu : IsUnit (2:B₀) := by simpa using Shift.small (k:=k) C (n:=2) (by decide)
  have hn : (2:B₀).natDegree=0 := by rw [←map_ofNat (Polynomial.C (R:=R₀)),natDegree_C]
  simpa using (hh.drop_scalar hu hn).drop_x.full (by omega)

theorem vertical_U0 (h : Constraints α j P) (hj : 6≤j)
    (hf : (P.F U x₀).natDegree≤5) (hg : P.g2.natDegree≤5) : U ∣ P.U0 U x₀ := by
  unfold Packet.U0
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2:ℕ)≠0)) _)
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _)) (dvd_mul_of_dvd_right (h.first_g hj hf hg) _)

theorem vertical_T1 (h : Constraints α j P) (hj : 6≤j)
    (hf : (P.F U x₀).natDegree≤5) (hg : P.g2.natDegree≤5) : U ∣ P.T1 U x₀ := by
  have hz : U ∣ U*(U^2* P.f1+2*U*x₀* P.f2+3*x₀^2* P.f3)+4*x₀^3* P.f4+2* P.U0 U x₀ :=
    dvd_add (dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right (h.first_f hj hf) _))
      (dvd_mul_of_dvd_right (h.vertical_U0 hj hf hg) _)
  convert hz using 1; unfold Packet.T1 Packet.U0;ring

theorem vertical_T0 (h : Constraints α j P) (hj : 6≤j)
    (hf : (P.F U x₀).natDegree≤5) : U^2 ∣ P.T0 U x₀ := by
  have hz : U^2 ∣ U^2*(U^2* P.f0+U*x₀* P.f1+x₀^2* P.f2)+x₀^3* P.F U x₀ :=
    dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right (h.second_f hj hf) _)
  convert hz using 1; unfold Packet.T0 Packet.F;ring

end Constraints
open Bevel
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} [CharP k 2130706433]

structure Narrow (H : Form k) : Prop where
  f4 : (band H 4 0 0).natDegree ≤ 4
  f3 : (band H 3 0 0).natDegree ≤ 5
  g2 : (band H 2 1 0).natDegree ≤ 5

theorem narrow (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hh : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hs : topSlope H=12) (hd : Raw.altitude 131071 H = 1310710+ϵ)
    (hv : (∑ i,(8-μ i)) < Four.bonus (Raw.altitude 131071 H)) :
    Narrow H := by
  have ht (a b : ℕ) (he : a+b=3 ∨ a+b=4) :
      (band H a b 0).natDegree ≤ 8-(a+b) := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_contra h
    obtain ⟨x,hx,h₀,h₁,h₂,h₃,_⟩ := band_source h
    have hw : Finsupp.weight slope x ≤ topSlope H := Finset.le_sup hx
    rw [slope_eq,deg_eq] at hw
    have hz : Finsupp.weight slope x = topSlope H := by rw [slope_eq,deg_eq];omega
    have hl := crest_bound hi hc hh hx hz (by omega : x 0<8) 131071
    change 262144 + 131071*x.degree ≤ (∑ i,(8-μ i)) + Raw.altitude 131071 H at hl
    rw [deg_eq] at hl
    unfold Four.bonus at hv
    omega
  exact ⟨ht 4 0 (by decide),ht 3 0 (by decide),ht 2 1 (by decide)⟩

theorem coeff_shift (hf : f.natDegree≤n) (β : k) :
    (taylor (C β) f).coeff n=f.coeff n := by
  rcases hf.eq_or_lt with h|h
  · rw [←h,coeff_taylor_natDegree,coeff_natDegree]
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];exact h),coeff_eq_zero_of_natDegree_lt h]

theorem degree_shift (hf : f.natDegree≤n) (β : k) :
    (taylor (C β) f).natDegree ≤ n := by rw [natDegree_taylor];exact hf

theorem Narrow.deg_F (h : Narrow H) (β : k) : ((sample H β).F U x₀).natDegree≤5 := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le ..).trans (degree_shift h.f3 _)
  exact natDegree_mul_le.trans (by rw [natDegree_X];have hz : (sample H β).f4.natDegree≤4 := degree_shift h.f4 _;omega)

theorem Narrow.deg_g2 (h : Narrow H) (β : k) : (sample H β).g2.natDegree≤5 :=
  degree_shift h.g2 _

def ridge (H : Form k) := (band H 2 1 0).coeff 5 + (band H 4 0 0).coeff 4

theorem Narrow.leading (h : Narrow H) (β : k) :
    ((sample H β).G x₀).coeff 5 = ridge H := by
  unfold Packet.G ridge sample
  simp only [coeff_add,mul_comm x₀,show (5:ℕ)=4+1 from rfl,coeff_mul_X]
  rw [coeff_shift h.g2,coeff_shift h.f4]

theorem ridge_high (hd : Raw.altitude 131071 H = 1310710+ϵ) :
    (ridge H).natDegree ≤ 262142+ϵ := by
  apply natDegree_add_le_of_degree_le
  · by_cases he : (band H 2 1 0).coeff 5=0
    · rw [he,natDegree_zero];omega
    have ht := band_high hd.le _ he;omega
  by_cases he : (band H 4 0 0).coeff 4=0
  · rw [he,natDegree_zero];omega
  have ht := band_high hd.le _ he;omega

theorem ridge_zero (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hh : ∀ i,Constraints (pin i) (μ i) (sample H (msg i)))
    (hn : Narrow H) (hd : Raw.altitude 131071 H = 1310710+ϵ)
    (hv : (∑ i,(8-μ i)) < Four.bonus (Raw.altitude 131071 H)) :
    ridge H = 0 := by
  by_contra he
  let c (i : ι) := if 8≤μ i then 2 else (0:ℕ)
  have hr : (∑ i,c i) ≤ 262142+ϵ := by
    apply le_trans _ (ridge_high hd)
    apply roots_bound (J:=univ) (μ:=c) hi he
    intro i _
    unfold c
    split
    next h =>
      rw [←hn.leading (msg i)]
      exact (hh i).second_g_prefix (by omega) 5 (by omega)
    simp
  have hs : 262144*2 ≤ (∑ i,c i)+2*(∑ i,(8-μ i)) := by
    rw [mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    exact sum_le_sum (fun i _ => by unfold c;split <;> omega)
  unfold Four.bonus at hv
  omega

theorem narrow_degree (hf : f.natDegree ≤ n+1) (hh : f.coeff (n+1)=0) :
    f.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i=n+1
  · rwa [he]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem Narrow.deg_G (h : Narrow H) (hz : ridge H = 0) (β : k) :
    ((sample H β).G x₀).natDegree≤4 := by
  apply narrow_degree _ ((h.leading β).trans hz)
  apply natDegree_add_le_of_degree_le (h.deg_g2 _)
  exact natDegree_mul_le.trans (by rw [natDegree_X];have hz : (sample H β).f4.natDegree≤4 := degree_shift h.f4 _;omega)


end Scalar7109.Plane
end
end ScalarTop

section ScalarTie
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Scalar7109.Plane.Gauge
open Aster71.Contact Polynomial Finset
open scoped Classical
variable {k L : Type} [Field k] [Field L] {α β : k}
local notation "R₀" => Polynomial k
local notation "B₀" => Polynomial (Polynomial k)
variable {φ : Polynomial k →+* L} {x y z : L} {a b c r θ δ : ℚ} {i j m n s t : ℕ}
variable {D F : Polynomial (Polynomial k)} {v : Gauge φ α}
local notation "t₀" => localX α
local notation "U" => C (localX α)
local notation "x₀" => Polynomial.X (R:=Polynomial k)

def leaf (φ : R₀ →+* L) (x : L) : B₀ →+* L := eval₂RingHom φ x
theorem leaf_eq (φ : R₀ →+* L) (x : L) (f : B₀) :
    leaf φ x f = eval x (f.map φ) := (eval_map ..).symm

theorem leaf_sum (φ : R₀ →+* L) (x : L) (f : B₀) :
    leaf φ x f = ∑ i ∈ f.support, φ (f.coeff i)*x^i := rfl

theorem leaf_X (φ : R₀ →+* L) (x : L) : leaf φ x x₀=x := eval₂_X ..
theorem leaf_C (φ : R₀ →+* L) (x : L) (p : R₀) : leaf φ x (C p)=φ p := eval₂_C ..
theorem leaf_dvd (hd : D ∣ F) (he : leaf φ x D=0) : leaf φ x F=0 :=
  eq_zero_of_zero_dvd (he ▸ map_dvd (leaf φ x) hd)

theorem tie {I : Type} {g : I → L} {J : Finset I} (v : Gauge φ α)
    (hn : J.Nonempty) (hg : ∀ i ∈ J,g i ≠ 0) (hz : ∑ i ∈ J,g i = 0) :
    ∃ i ∈ J, ∃ j ∈ J, i≠j ∧ v.ord (g i)=v.ord (g j) ∧ ∀ l ∈ J,v.ord (g i) ≤ v.ord (g l) := by
  obtain ⟨i,hi,hl⟩ := J.exists_min_image (fun i => v.ord (g i)) hn
  have he : g i + ∑ j ∈ J.erase i,g j = 0 := (add_sum_erase _ _ hi).trans hz
  have hne : (J.erase i).Nonempty := by
    by_contra ha
    rw [not_nonempty_iff_eq_empty.mp ha,sum_empty,add_zero] at he
    exact hg _ hi he
  obtain ⟨j,hj,ht⟩ := (J.erase i).exists_min_image (fun i => v.ord (g i)) hne
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  refine ⟨i,hi,j,hj',hne.symm,le_antisymm (hl _ hj') ?_,hl⟩
  by_contra! h
  exact (v.value_lt (hg _ hi) (v.sum fun i hi => (v.exact_order (g i)).relax (ht _ hi)) h).1 he

theorem term_ord (v : Gauge φ α) (hi : Function.Injective φ) (hx : x≠0) (h : i∈D.support) :
    v.ord (φ (D.coeff i)*x^i) = (rootMultiplicity α (D.coeff i):ℚ) + i*v.ord x := by
  have he := mem_support_iff.mp h
  rw [v.mul ((map_ne_zero_iff _ hi).mpr he) (pow_ne_zero _ hx),v.base he,v.value_pow hx]

def margin (θ : ℚ) := if 1<2*θ then 2*(1-θ) else 1-θ

theorem step_cost (hθ : 0<θ) (hθ' : θ<1) (hij : i<j)
    (he : (m:ℚ)+i*θ=n+j*θ) (hs : s≤m+i) :
    (s:ℚ)*θ+margin θ ≤ m+i*θ ∧ (j≤2 → 2*θ=1) := by
  have h₀ : (i:ℚ)+1≤j := by exact_mod_cast hij
  have h₁ : n<m := by
    have : (n:ℚ)<m := by nlinarith
    exact_mod_cast this
  have h₂ : i+2≤j := by
    by_contra! hh
    rw [show j=i+1 by omega] at he
    push_cast at he
    have h : (n:ℚ)+1≤m := by exact_mod_cast h₁
    linarith
  have h₃ : (i:ℚ)+2≤j := by exact_mod_cast h₂
  have h₄ : (s:ℚ)≤m+i := by exact_mod_cast hs
  have h₅ : (n:ℚ)+1≤m := by exact_mod_cast h₁
  constructor
  · unfold margin
    split
    next h =>
      have h₆ : (n:ℚ)+2≤m := by
        by_contra! hg
        have ha : m<n+2 := by exact_mod_cast hg
        have ht : (m:ℚ)=n+1 := by exact_mod_cast (show m=n+1 by omega)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h₄ hθ.le]
    nlinarith [mul_le_mul_of_nonneg_right h₄ hθ.le]
  intro hj
  rw [show i=0 by omega,show j=2 by omega] at he
  norm_num at he
  have h₆ : m<n+2 := by
    have : (m:ℚ)<n+2 := by linarith
    exact_mod_cast this
  have ht : (m:ℚ)=n+1 := by exact_mod_cast (show m=n+1 by omega)
  linarith

theorem tie_bound (hi : Function.Injective φ) (hd : D≠0) (he : leaf φ x D=0)
    (hv : vanish t₀ s D) (hx : x≠0) (hθ : 0<v.ord x) (hθ' : v.ord x<1) :
    (∀ i ∈ D.support,(s:ℚ)*v.ord x+margin (v.ord x) ≤ v.ord (φ (D.coeff i)*x^i)) ∧
    (D.natDegree≤2 → 2*v.ord x=1) := by
  rw [leaf_sum] at he
  obtain ⟨i,hi',j,hj,hij,heq,hl⟩ := v.tie (support_nonempty.mpr hd)
    (fun i hh => mul_ne_zero ((map_ne_zero_iff _ hi).mpr (mem_support_iff.mp hh))
      (pow_ne_zero i hx)) he
  have h (i j : ℕ) (hi' : i ∈ D.support) (hj : j ∈ D.support) (hij : i<j)
      (heq : v.ord (φ (D.coeff i)*x^i)=v.ord (φ (D.coeff j)*x^j)) :
      (s:ℚ)*v.ord x+margin (v.ord x) ≤ v.ord (φ (D.coeff i)*x^i) ∧
      (D.natDegree≤2 → 2*v.ord x=1) := by
    rw [v.term_ord hi hx hi',v.term_ord hi hx hj] at heq
    have hs := (le_rootMultiplicity_iff (mem_support_iff.mp hi')).mpr (hv i)
    rw [v.term_ord hi hx hi']
    exact (step_cost hθ hθ' hij heq (show s ≤ rootMultiplicity α (D.coeff i)+i by omega)).imp_right
      (fun hm hg => hm ((le_natDegree_of_mem_supp _ hj).trans hg))
  rcases hij.lt_or_gt with hlt|hgt
  · obtain ⟨ha,hb⟩ := h i j hi' hj hlt heq
    exact ⟨fun i hi => ha.trans (hl i hi),hb⟩
  obtain ⟨ha,hb⟩ := h j i hj hi' hgt heq.symm
  exact ⟨fun i hi => ha.trans (heq.ge.trans (hl i hi)),hb⟩

theorem nat_value (v : Gauge φ α) (n : ℕ) : v.AtLeast (n:L) 0 := by
  simpa using v.poly (n:R₀)
theorem AtLeast.scale (h : v.AtLeast x a) (n : ℕ) : v.AtLeast ((n:L)*x) a :=
  ((v.nat_value n).mul h).relax (zero_add _).ge
theorem AtLeast.scale' (h : v.AtLeast x a) (n : ℕ) : v.AtLeast (x*(n:L)) a := by
  rw [mul_comm]; exact h.scale n
theorem AtLeast.product (h : v.AtLeast x a) (g : v.AtLeast y b) (he : c≤a+b) :
    v.AtLeast (x*y) c := (h.mul g).relax he

theorem eval_bound (v : Gauge φ α) (ht : U^n ∣ F) (hd : F.natDegree≤m)
    (hx : x≠0) (hx' : v.ord x≤0) :
    v.AtLeast (leaf φ x F) ((m:ℚ)*v.ord x+n) := by
  rw [leaf_sum]
  apply v.sum
  intro i hi
  have hg := mem_support_iff.mp hi
  rw [←map_pow,C_dvd_iff_dvd_coeff] at ht
  have hr := (le_rootMultiplicity_iff hg).mpr (ht i)
  have hr' : (n:ℚ)≤rootMultiplicity α (F.coeff i) := by exact_mod_cast hr
  have hm : (i:ℚ)≤m := by exact_mod_cast ((le_natDegree_of_mem_supp _ hi).trans hd)
  have ha := v.exact_order (φ (F.coeff i))
  rw [v.base hg] at ha
  exact (ha.mul ((v.exact_order x).pow i)).relax (by nlinarith)

theorem eval_order (v : Gauge φ α) (ht : U^n ∣ F) (hv : vanish t₀ m F)
    (hx : v.AtLeast x θ) (ha : 0≤θ) (hb : θ≤1) :
    v.AtLeast (leaf φ x F) ((m:ℚ)*θ+n*(1-θ)) := by
  rw [leaf_sum]
  apply v.sum
  intro i hi
  have hg := mem_support_iff.mp hi
  rw [←map_pow,C_dvd_iff_dvd_coeff] at ht
  have hr := (le_rootMultiplicity_iff hg).mpr (ht i)
  have hr' : (n:ℚ)≤rootMultiplicity α (F.coeff i) := by exact_mod_cast hr
  have hm := (le_rootMultiplicity_iff hg).mpr (hv i)
  have hm' : (m:ℚ)≤rootMultiplicity α (F.coeff i)+i := by
    exact_mod_cast (show m≤rootMultiplicity α (F.coeff i)+i by omega)
  have hc := v.exact_order (φ (F.coeff i))
  rw [v.base hg] at hc
  exact (hc.mul (hx.pow i)).relax (by nlinarith [mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr hb), mul_le_mul_of_nonneg_right hm' ha])

theorem eval_order' (v : Gauge φ α) (hv : vanish t₀ m F)
    (hx : v.AtLeast x θ) (ha : 0≤θ) (hb : θ≤1) :
    v.AtLeast (leaf φ x F) ((m:ℚ)*θ) := by
  simpa using v.eval_order (n:=0) (by simp) hv hx ha hb

theorem deriv_full (v : Gauge φ α) (hv : vanish t₀ s D) (hx : v.AtLeast x 1) :
    v.AtLeast (leaf φ x (derivative D)) ((s:ℚ)-1) := by
  have hh : vanish t₀ (s-1) (derivative D) := by
    intro i
    rw [coeff_derivative,show s-1-i=s-(i+1) by omega]
    exact dvd_mul_of_dvd_left (hv _) _
  apply (v.eval_order' hh hx zero_le_one le_rfl).relax
  rw [mul_one,sub_le_iff_le_add]
  exact_mod_cast (by omega : s≤s-1+1)

theorem deriv_inner (v : Gauge φ α) (hi : Function.Injective φ)
    (hd : D≠0) (he : leaf φ x D=0) (hv : vanish t₀ s D)
    (hx : x≠0) (hθ : 0<v.ord x) (hθ' : v.ord x<1) :
    v.AtLeast (leaf φ x (derivative D)) (((s:ℚ)-1)*v.ord x+margin (v.ord x)) ∧
    (D.natDegree≤2 → 2*v.ord x=1) := by
  obtain ⟨hl,hg⟩ := tie_bound hi hd he hv hx hθ hθ'
  refine ⟨?_,hg⟩
  rw [leaf_sum]
  apply v.sum
  intro i hi'
  have hc := mem_support_iff.mp hi'
  rw [coeff_derivative] at hc ⊢
  have hm := left_ne_zero_of_mul hc
  have ht := hl _ (mem_support_iff.mpr hm)
  rw [v.term_ord hi hx (mem_support_iff.mpr hm)] at ht
  push_cast at ht
  rw [map_mul]
  have hh := v.exact_order (φ (D.coeff (i+1)))
  rw [v.base hm] at hh
  exact ((hh.mul (v.poly _)).mul ((v.exact_order x).pow _)).relax (by linarith)

theorem deriv_pole (v : Gauge φ α) (D : B₀) (hx : x≠0) (ha : v.ord x≤0) :
    v.AtLeast (leaf φ x (derivative D)) (((D.natDegree-1:ℕ):ℚ)*v.ord x) := by
  simpa using v.eval_bound (n:=0) (by simp) (natDegree_derivative_le D) hx ha

structure Near (v : Gauge φ α) (x : L) (n : ℕ) (θ δ : ℚ) : Prop where
  lo : 0<θ
  hi : θ≤1
  order : v.AtLeast x θ
  cost : 1-θ≤δ
  boost : 1<2*θ → 2*(1-θ)≤δ
  inner : θ<1 → x≠0 ∧ v.ord x=θ
  small : n≤2 → θ=1 ∨ 2*θ=1

theorem classify (v : Gauge φ α) (hi : Function.Injective φ) (hd : D≠0) (he : leaf φ x D=0)
    (hv : vanish t₀ s D) :
    (x≠0 ∧ v.ord x≤0 ∧ v.mass x=0 ∧ v.clipped 0 x=v.ord x) ∨
    (v.clipped 0 x=0 ∧ ∃ δ : ℚ,Near v x D.natDegree (v.mass x) δ ∧
      v.AtLeast (leaf φ x (derivative D)) (((s:ℚ)-1)*v.mass x+δ)) := by
  by_cases h : v.AtLeast x 1
  · have hh : v.clipped 0 x=0 := by
      by_cases hx : x=0
      · simp [clipped,hx]
      rw [clipped,if_neg hx,min_eq_right (by linarith [h hx] : 0≤v.ord x)]
    have hm : v.mass x=1 := by
      by_cases hx : x=0
      · exact v.mass_zero hx
      rw [mass,hh,sub_zero,clipped,if_neg hx,min_eq_right (h hx)]
    rw [hm];right
    refine ⟨hh,0,⟨by norm_num,le_rfl,h,by norm_num,by norm_num,by norm_num,by simp⟩,?_⟩
    simpa using v.deriv_full hv h
  unfold AtLeast at h;push Not at h
  obtain ⟨hx,h⟩ := h
  rw [v.mass_value hx,min_eq_left h.le,clipped,if_neg hx]
  rcases le_or_gt (v.ord x) 0 with ho|ho
  · left;rw [min_eq_left ho,sub_self];exact ⟨hx,ho,rfl,rfl⟩
  right
  rw [min_eq_right ho.le,sub_zero]
  obtain ⟨ht,hs⟩ := v.deriv_inner hi hd he hv hx ho h
  refine ⟨rfl,margin (v.ord x),⟨ho,h.le,v.exact_order _,?_,?_,fun _ => ⟨hx,rfl⟩,?_⟩,ht⟩
  · unfold margin;split <;> linarith
  · intro hg;rw [margin,if_pos hg]
  exact fun hh => Or.inr (hs hh)

end Scalar7109.Plane.Gauge
end
end ScalarTie

section ScalarInner
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Scalar7109.Plane.Gauge
open Aster71.Contact Polynomial Finset
open scoped Classical
variable {k L : Type} [Field k] [Field L] {α β : k}
local notation "R₀" => Polynomial k
local notation "B₀" => Polynomial (Polynomial k)
variable {φ : Polynomial k →+* L} {x y z : L} {a b c r θ δ : ℚ} {i j m n s t : ℕ}
variable {D F : Polynomial (Polynomial k)} {v : Gauge φ α}
local notation "t₀" => localX α
local notation "U" => C (localX α)
local notation "x₀" => Polynomial.X (R:=Polynomial k)

variable {H : Form k} {P : Packet L} {u : L} {q : ℚ}

structure Signals (v : Gauge φ α) (P : Packet L) (x u : L) (j : ℕ) (θ : ℚ) : Prop where
  un : u≠0
  ut : v.ord u=1
  xf : v.AtLeast x θ
  ht0 : 6≤j → v.AtLeast (P.T0 u x) (2+(j+2)*θ)
  ht1 : 6≤j → v.AtLeast (P.T1 u x) (1+(j+1)*θ)
  ht2 : v.AtLeast (P.T2 u x) (j*θ)
  ht3 : v.AtLeast (P.T3 u x) (((j:ℚ)-2)*θ)
  ht4 : v.AtLeast P.f4 (((j:ℚ)-4)*θ)
  hu0 : 6≤j → v.AtLeast (P.U0 u x) (1+((j:ℚ)-1)*θ)
  hu1 : v.AtLeast (P.U1 u x) (((j:ℚ)-1)*θ)
  hu2 : 6≤j → v.AtLeast P.g2 (1+((j:ℚ)-4)*θ)
  hf : 6≤j → v.AtLeast (P.F u x) (2+((j:ℚ)-5)*θ)
  hg : 7≤j → v.AtLeast (P.G x) (2+((j:ℚ)-5)*θ)
  hf0 : v.AtLeast P.f0 (((j:ℚ)-4)*θ)
  hf1 : v.AtLeast P.f1 (((j:ℚ)-4)*θ)
  hg0 : v.AtLeast P.g0 (((j:ℚ)-3)*θ)

def pull (φ : R₀ →+* L) (x : L) (P : Packet B₀) : Packet L :=
  ⟨leaf φ x P.f0,
   leaf φ x P.f1,
   leaf φ x P.f2,
   leaf φ x P.f3,
   leaf φ x P.f4,
   leaf φ x P.g0,
   leaf φ x P.g1,
   leaf φ x P.g2,
   leaf φ x P.a,
   leaf φ x P.b⟩

theorem signals [CharP k 2130706433] (v : Gauge φ α) (hi : Function.Injective φ) (hn : Narrow H)
    (hz : ridge H=0) (hc : Constraints α j (sample H β)) (hx : v.AtLeast x θ)
    (ht : 0≤θ) (ht' : θ≤1) : Signals v (pull φ x (sample H β)) x (φ t₀) j θ := by
  have hf := hn.deg_F (α:=α) β
  have hg := hn.deg_g2 β
  have hu : φ t₀≠0 := (map_ne_zero_iff _ hi).mpr (X_sub_C_ne_zero α)
  refine ⟨hu,v.value_t,hx,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hj
    have he := v.eval_order (hc.vertical_T0 hj hf) hc.hT0 hx ht ht'
    simp only [Packet.T0,pull,map_add,map_mul,map_pow,map_ofNat,leaf_X,leaf_C] at he ⊢
    apply he.relax
    push_cast; linarith
  · intro hj
    have hv := hc.vertical_T1 hj hf hg
    have hv := (pow_one U).dvd.trans hv
    have he := v.eval_order (hv) hc.hT1 hx ht ht'
    simp only [Packet.T1,pull,map_add,map_mul,map_pow,map_ofNat,leaf_X,leaf_C] at he ⊢
    apply he.relax
    push_cast; linarith
  · have he := v.eval_order' hc.hT2 hx ht ht'
    simp only [Packet.T2,pull,map_add,map_mul,map_pow,map_ofNat,leaf_X,leaf_C] at he ⊢
    apply he.relax
    push_cast; linarith
  · have he := v.eval_order' hc.hT3 hx ht ht'
    simp only [Packet.T3,pull,map_add,map_mul,map_pow,map_ofNat,leaf_X,leaf_C] at he ⊢
    apply he.relax
    have hr : (j:ℚ)-2≤((j-2:ℕ):ℚ) := by
      rw [sub_le_iff_le_add];exact_mod_cast (by omega : j≤j-2+2)
    push_cast
    linarith [mul_le_mul_of_nonneg_right hr ht]
  · have he := v.eval_order' hc.ord_f4 hx ht ht'
    apply he.relax
    have hr : (j:ℚ)-4≤((j-4:ℕ):ℚ) := by
      rw [sub_le_iff_le_add];exact_mod_cast (by omega : j≤j-4+4)
    push_cast
    linarith [mul_le_mul_of_nonneg_right hr ht]
  · intro hj
    have hv := hc.vertical_U0 hj hf hg
    have hv := (pow_one U).dvd.trans hv
    have he := v.eval_order (hv) hc.hU0 hx ht ht'
    simp only [Packet.U0,pull,map_add,map_mul,map_pow,map_ofNat,leaf_X,leaf_C] at he ⊢
    apply he.relax
    push_cast; linarith
  · have he := v.eval_order' hc.hU1 hx ht ht'
    simp only [Packet.U1,pull,map_add,map_mul,map_pow,map_ofNat,leaf_X,leaf_C] at he ⊢
    apply he.relax
    have hr : (j:ℚ)-1≤((j-1:ℕ):ℚ) := by
      rw [sub_le_iff_le_add];exact_mod_cast (by omega : j≤j-1+1)
    push_cast
    linarith [mul_le_mul_of_nonneg_right hr ht]
  · intro hj
    have hv := hc.first_g hj hf hg
    have hv := (pow_one U).dvd.trans hv
    have he := v.eval_order (hv) hc.ord_g2 hx ht ht'
    apply he.relax
    have hr : (j:ℚ)-3≤((j-3:ℕ):ℚ) := by
      rw [sub_le_iff_le_add];exact_mod_cast (by omega : j≤j-3+3)
    push_cast
    linarith [mul_le_mul_of_nonneg_right hr ht]
  · intro hj
    have hord : vanish t₀ (j-3) ((sample H β).F U x₀) := by
      unfold Packet.F
      simpa only [pow_one] using
        ((hc.ord_f3.raiseU 1).relax (by omega : j-3≤j-4+1)).add ((hc.ord_f4.raiseX 1).relax (by omega))
    have he := v.eval_order (hc.second_f hj hf) hord hx ht ht'
    simp only [Packet.F,pull,map_add,map_mul,map_pow,map_ofNat,leaf_X,leaf_C] at he ⊢
    apply he.relax
    have hr : (j:ℚ)-3≤((j-3:ℕ):ℚ) := by
      rw [sub_le_iff_le_add];exact_mod_cast (by omega : j≤j-3+3)
    push_cast
    linarith [mul_le_mul_of_nonneg_right hr ht]
  · intro hj
    have hvert := (hc.second_g_prefix (by omega)).full ((hn.deg_G hz β).trans_lt (by omega))
    have hord : vanish t₀ (j-3) ((sample H β).G x₀) := by
      unfold Packet.G
      simpa only [pow_one] using hc.ord_g2.add ((hc.ord_f4.raiseX 1).relax (by omega))
    have he := v.eval_order (hvert) hord hx ht ht'
    simp only [Packet.G,pull,map_add,map_mul,map_pow,map_ofNat,leaf_X,leaf_C] at he ⊢
    apply he.relax
    have hr : (j:ℚ)-3≤((j-3:ℕ):ℚ) := by
      rw [sub_le_iff_le_add];exact_mod_cast (by omega : j≤j-3+3)
    push_cast
    linarith [mul_le_mul_of_nonneg_right hr ht]
  · have he := v.eval_order' hc.ord_f0 hx ht ht'
    apply he.relax
    have hr : (j:ℚ)-4≤((j-4:ℕ):ℚ) := by
      rw [sub_le_iff_le_add];exact_mod_cast (by omega : j≤j-4+4)
    push_cast
    linarith [mul_le_mul_of_nonneg_right hr ht]
  · have he := v.eval_order' hc.ord_f1 hx ht ht'
    apply he.relax
    have hr : (j:ℚ)-4≤((j-4:ℕ):ℚ) := by
      rw [sub_le_iff_le_add];exact_mod_cast (by omega : j≤j-4+4)
    push_cast
    linarith [mul_le_mul_of_nonneg_right hr ht]
  · have he := v.eval_order' hc.ord_g0 hx ht ht'
    apply he.relax
    have hr : (j:ℚ)-3≤((j-3:ℕ):ℚ) := by
      rw [sub_le_iff_le_add];exact_mod_cast (by omega : j≤j-3+3)
    push_cast
    linarith [mul_le_mul_of_nonneg_right hr ht]

def pain (n : ℕ) (δ : ℚ) := if n≤2 then 0 else δ

theorem Near.nonneg (h : Near v x n θ δ) : 0≤δ := by linarith [h.cost,h.hi]
theorem Near.pain_nn (h : Near v x n θ δ) : 0≤pain n δ := by
  unfold pain;split
  · exact le_rfl
  exact h.nonneg

namespace Signals
theorem cancel_u (e : Signals v P x u j θ) (h : v.AtLeast (u^m*y) a)
    (hb : b+m≤a) : v.AtLeast y b := by
  apply (h.unmul (pow_ne_zero m e.un)).relax
  rw [v.value_pow e.un,e.ut,mul_one]
  exact le_sub_iff_add_le.mpr hb

theorem cancel_ux (e : Signals v P x u j θ) (h : v.AtLeast (u^m*x^s*y) a)
    (hx : x≠0) (he : v.ord x=θ) (hb : b+m+s*θ≤a) : v.AtLeast y b := by
  have hh := h.unmul (mul_ne_zero (pow_ne_zero m e.un) (pow_ne_zero s hx))
  rw [v.mul (pow_ne_zero m e.un) (pow_ne_zero s hx),v.value_pow e.un,v.value_pow hx,e.ut,he,mul_one] at hh
  exact hh.relax (by linarith)

theorem simple4 (e : Signals v P x u j θ) (h : Near v x n θ δ) (hj : 7≤j)
    (h₂ : P.g2=0) : v.AtLeast P.f4 (2+((j:ℚ)-6)*θ) := by
  rcases h.hi.eq_or_lt with hθ|hθ
  · exact e.ht4.relax (by rw [hθ];linarith)
  have he := e.hg hj
  rw [Packet.G,h₂,zero_add] at he
  obtain ⟨hx,ho⟩ := h.inner hθ
  exact (he.unmul hx).relax (by rw [ho];linarith)

theorem simple3 (e : Signals v P x u j θ)
    (h₂ : P.g2=0) (h₄ : P.f4=0) :
    v.AtLeast P.f3 (((j:ℚ)-2)*θ-1) := by
  have he := e.ht3
  simp only [Packet.T3,h₂,h₄,mul_zero,add_zero] at he
  simpa only [e.ut] using he.unmul e.un

theorem simple2 (e : Signals v P x u j θ)
    (h₂ : P.g2=0) (h₁ : P.g1=0) (h₄ : P.f4=0) (h₃ : P.f3=0) :
    v.AtLeast P.f2 ((j:ℚ)*θ-2) := by
  have he := e.ht2
  simp only [Packet.T2,h₂,h₁,h₄,h₃,mul_zero,add_zero] at he
  exact e.cancel_u he (by norm_num)

theorem simple_g1 (e : Signals v P x u j θ) (h₂ : P.g2=0) (hb : P.b=0) :
    v.AtLeast P.g1 (((j:ℚ)-1)*θ-1) := by
  have he := e.hu1
  simp only [Packet.U1,h₂,hb,mul_zero,add_zero] at he
  simpa only [e.ut] using he.unmul e.un

theorem near0 (e : Signals v P x u j θ) (h : Near v x n θ δ) (hj : 6≤j)
    (h₄ : P.f4=0) (h₃ : P.f3=0) (h₂ : P.f2=0) (h₁ : P.f1=0) :
    v.AtLeast P.f0 ((j:ℚ)*θ-4*δ) := by
  have he := e.ht0 hj
  simp only [Packet.T0,h₄,h₃,h₂,h₁,mul_zero,add_zero] at he
  exact e.cancel_u he (by push_cast; linarith [h.cost,h.nonneg])

theorem near1 (e : Signals v P x u j θ) (h : Near v x n θ δ) (hj : 6≤j)
    (g₂ : P.g2=0) (g₁ : P.g1=0) (g₀ : P.g0=0)
    (h₄ : P.f4=0) (h₃ : P.f3=0) (h₂ : P.f2=0) :
    v.AtLeast P.f1 (((j:ℚ)-1)*θ-2*δ) := by
  have he := e.ht1 hj
  simp only [Packet.T1,g₂,g₁,g₀,h₄,h₃,h₂,mul_zero,add_zero] at he
  exact e.cancel_u he (by push_cast; linarith [h.cost,h.nonneg])


theorem near_g0 (e : Signals v P x u j θ) (h : Near v x n θ δ)
    (he : v.AtLeast (P.U0 u x) ((j+1)*θ)) (g₂ : P.g2=0) (g₁ : P.g1=0) :
    v.AtLeast P.g0 (((j:ℚ)-1)*θ-2*δ) := by
  simp only [Packet.U0,g₂,g₁,mul_zero,add_zero] at he
  exact e.cancel_u he (by push_cast;linarith [h.cost,h.nonneg])

theorem near_g1 (e : Signals v P x u j θ) (h : Near v x n θ δ) (hj : 6≤j)
    (g₂ : P.g2=0) (hb : P.b=0) :
    v.AtLeast P.g1 (((j:ℚ)-2)*θ-pain n δ) := by
  rcases h.hi.eq_or_lt with ht|ht
  · exact (e.simple_g1 g₂ hb).relax (by rw [ht];linarith [h.pain_nn])
  by_cases hθ : 1<2*θ
  · have ha : ¬n≤2 := by intro he; rcases h.small he with hm|hm <;> linarith
    exact (e.simple_g1 g₂ hb).relax (by rw [pain,if_neg ha];linarith [h.cost])
  obtain ⟨hx,ho⟩ := h.inner ht
  have he := e.hu0 hj
  simp only [Packet.U0,g₂,mul_zero,add_zero] at he
  have hg := ((v.exact_order u).pow 2).mul e.hg0
  rw [e.ut] at hg
  let a := 1+((j:ℚ)-1)*θ
  have hf := he.sub (hg.relax (by dsimp [a];push_cast; linarith : a≤_))
  rw [add_sub_cancel_left] at hf
  apply (hf.unmul (mul_ne_zero e.un hx)).relax
  rw [v.mul e.un hx,e.ut,ho]
  linarith [h.pain_nn]

theorem near2 (e : Signals v P x u j θ) (h : Near v x n θ δ) (hj : 6≤j)
    (g₂ : P.g2=0) (g₁ : P.g1=0) (g₀ : P.g0=0)
    (h₄ : P.f4=0) (h₃ : P.f3=0) :
    v.AtLeast P.f2 (((j:ℚ)-2)*θ-pain n δ) := by
  have hl := e.simple2 g₂ g₁ h₄ h₃
  rcases h.hi.eq_or_lt with ht|ht
  · exact hl.relax (by rw [ht];linarith [h.pain_nn])
  by_cases hθ : 1<2*θ
  · have ha : ¬n≤2 := by intro he; rcases h.small he with hm|hm <;> linarith
    exact hl.relax (by rw [pain,if_neg ha];linarith [h.boost hθ])
  have hp : 1-2*θ≤pain n δ := by
    unfold pain
    split
    next hn => rcases h.small hn with hm|hm <;> linarith
    linarith [h.cost,h.lo]
  obtain ⟨hx,ho⟩ := h.inner ht
  let a := 1+((j:ℚ)+2)*θ
  have ha : v.AtLeast (x* P.T1 u x) a := (e.xf.mul (e.ht1 hj)).relax (by unfold a;linarith)
  have hb : v.AtLeast (P.T0 u x) a := (e.ht0 hj).relax (by unfold a;linarith)
  have hc : v.AtLeast (u^4* P.f0) a := (((v.exact_order u).pow 4).mul e.hf0).relax
    (by unfold a;rw [e.ut];push_cast;linarith)
  have he : v.AtLeast (u^2*x^2* P.f2) a := by
    convert (ha.sub hb).add hc using 1
    unfold Packet.T1 Packet.T0
    rw [g₂,g₁,g₀,h₄,h₃]
    ring
  exact e.cancel_ux he hx ho (by unfold a;push_cast;linarith)

theorem near3 (e : Signals v P x u j θ) (h : Near v x n θ δ) (hj : 6≤j)
    (g₂ : P.g2=0) (g₁ : P.g1=0) (g₀ : P.g0=0) (h₄ : P.f4=0) :
    v.AtLeast P.f3 (1+((j:ℚ)-4)*θ-pain n δ) := by
  have hl := e.simple3 g₂ h₄
  rcases h.hi.eq_or_lt with ht|ht
  · exact hl.relax (by rw [ht];linarith [h.pain_nn])
  by_cases hθ : 1<2*θ
  · have ha : ¬n≤2 := by intro he; rcases h.small he with hm|hm <;> linarith
    exact hl.relax (by rw [pain,if_neg ha];linarith [h.boost hθ])
  by_cases hn : n≤2
  · have hp := (h.small hn).resolve_left (ne_of_lt ht)
    obtain ⟨hx,ho⟩ := h.inner ht
    let a := 2+((j:ℚ)-1)*θ
    have ha : v.AtLeast (x* P.T1 u x) a := (e.xf.mul (e.ht1 hj)).relax (by unfold a;linarith)
    have hb : v.AtLeast (P.T0 u x) a := (e.ht0 hj).relax (by unfold a;linarith)
    have hc : v.AtLeast (u^4* P.f0) a := (((v.exact_order u).pow 4).mul e.hf0).relax
      (by unfold a;rw [e.ut];push_cast;linarith)
    have hd : v.AtLeast (u^3*x* P.f1) a :=
      ((((v.exact_order u).pow 3).mul e.xf).mul e.hf1).relax
        (by unfold a;rw [e.ut];push_cast;linarith)
    have he : v.AtLeast (u^1*x^3* P.f3) a := by
      convert (((ha.sub (hb.scale 2)).add (hc.scale 2)).add hd) using 1
      unfold Packet.T1 Packet.T0
      rw [g₂,g₁,g₀,h₄]
      push_cast;ring
    exact e.cancel_ux he hx ho (by unfold a;push_cast;linarith [h.pain_nn])
  have ha := e.hf hj
  rw [Packet.F,h₄,mul_zero,add_zero] at ha
  exact (ha.unmul e.un).relax (by rw [pain,if_neg hn,e.ut];linarith [h.cost])
end Signals

open Shift
theorem strong_u0 [CharP k 2130706433] (v : Gauge φ α) (hu : Aster71.Raw.index H=4)
    (hp : Aster71.DoubleCut.topPair H=1) (hh : Precision α β H j)
    (hx : v.AtLeast x θ) (ht : 0≤θ) (ht' : θ≤1)
    (ha : (pull φ x (sample H β)).a=0) (hb : (pull φ x (sample H β)).b=0) :
    v.AtLeast ((pull φ x (sample H β)).U0 (φ t₀) x) ((j+1)*θ) := by
  have hT0 : lineX α^j ∣ tube α β (JT0 α H) := by rw [init α hu hp];exact hh.divides
  have hU0 : lineX α^j ∣ tube α β (JU0 α H) := by
    rw [←stepU0];exact edge_step hT0
  have he := v.eval_order' (projU0 hU0) hx ht ht'
  simp only [pull] at ha hb
  simpa only [Packet.U0,pull,map_add,map_mul,map_pow,map_ofNat,leaf_X,leaf_C,ha,hb,
    mul_zero,add_zero,Nat.sub_zero,Nat.cast_add,Nat.cast_one,add_comm (1:ℚ)] using he

end Scalar7109.Plane.Gauge
end
end ScalarInner

section ScalarCharge
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Scalar7109.Plane
open Aster71.Contact Polynomial Finset
open scoped Classical
variable {k L : Type} [Field k] [Field L] {α β : k}
local notation "R₀" => Polynomial k
local notation "B₀" => Polynomial (Polynomial k)
variable {φ : Polynomial k →+* L} {x y z : L} {a b c θ δ : ℚ} {i j m n s t p w r : ℕ}
variable {D F : Polynomial (Polynomial k)} {v : Gauge φ α}
local notation "t₀" => localX α
local notation "U" => C (localX α)
local notation "x₀" => Polynomial.X (R:=Polynomial k)

inductive Pick {R : Type} [CommRing R] (P : Packet R) (accept : R → Prop) : ℕ → R → Prop
  | g2 : Pick P accept 3 P.g2
  | g1 : accept P.g2 → Pick P accept 2 P.g1
  | g0 : accept P.g2 → accept P.g1 → Pick P accept 1 P.g0
  | f4 : accept P.g2 → accept P.g1 → accept P.g0 → Pick P accept 4 P.f4
  | f3 : accept P.g2 → accept P.g1 → accept P.g0 → accept P.f4 → Pick P accept 3 P.f3
  | f2 : accept P.g2 → accept P.g1 → accept P.g0 → accept P.f4 → accept P.f3 → Pick P accept 2 P.f2
  | f1 : accept P.g2 → accept P.g1 → accept P.g0 → accept P.f4 → accept P.f3 → accept P.f2 → Pick P accept 1 P.f1
  | f0 : accept P.g2 → accept P.g1 → accept P.g0 → accept P.f4 → accept P.f3 → accept P.f2 → accept P.f1 → Pick P accept 0 P.f0
  | disc : Pick P accept 9 1

def power (r n : ℕ) : ℕ :=
  if r=0 then 4 else if r=1 then 2 else if r=4 then (if n≤4 then 0 else 1) else if r=9 then 1 else if n≤2 then 0 else 1

def pad (r n : ℕ) : ℕ :=
  if r=4 then (if n≤4 then 3 else 4) else if r=3 then 5 else if r=9 then 0 else 10-r

def liftAt (r j : ℕ) : ℕ :=
  if 7≤j then (if r=3 then 1 else if r=4 then 2 else 0) else 0

def active (r n j s : ℕ) : Prop :=
  r≠9 ∧ (6≤j ∨ (r=2 ∧ (2-power r n)*(n-s) ≤ (j-r)*s ∧ 2≤j))
instance (r n j s : ℕ) : Decidable (active r n j s) := by unfold active;infer_instance

def toll (r n j s : ℕ) :=
  power r n * (s*(s-1)) +
  if active r n j s then
    if 6≤j then (j-r)*s+liftAt r j*(n-s) else (j-r)*s-(2-power r n)*(n-s)
  else 0

def height (r n j s : ℕ) : ℚ :=
  if active r n j s then (j:ℚ)-r else 0
def gain (r n j s : ℕ) : ℚ :=
  if active r n j s then
    if 6≤j then (liftAt r j:ℚ) else (power r n:ℚ)-2
  else 0

def rate (r n j s : ℕ) : ℚ :=
  power r n*((s:ℚ)-1)+height r n j s

theorem total (hs : s≤n) (hr : r≤4 ∨ r=9) :
    (toll r n j s:ℚ) = rate r n j s*s+gain r n j s*((n:ℚ)-s) := by
  have ht : ((s*(s-1):ℕ):ℚ) = ((s:ℚ)-1)*s := by
    by_cases he : s=0
    · simp [he]
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤s),Nat.cast_one,mul_comm]
  unfold toll rate height gain
  rw [Nat.cast_add,Nat.cast_mul,ht]
  by_cases ha : active r n j s
  · simp only [if_pos ha]
    unfold active at ha
    by_cases hj : 6≤j
    · rw [if_pos hj,if_pos hj,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : r≤j),
        Nat.cast_sub hs]; ring
    have hz : (2-power r n)*(n-s) ≤ (j-r)*s := (ha.2.resolve_left hj).2.1
    have hp : power r n≤2 := by
      rw [(ha.2.resolve_left hj).1];change (if n≤2 then 0 else 1)≤2;split <;> decide
    rw [if_neg hj,if_neg hj,Nat.cast_sub hz,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : r≤j),
      Nat.cast_sub hs,Nat.cast_sub hp];push_cast;ring
  simp only [if_neg ha];push_cast;ring

namespace Gauge
variable {P : Packet L} {u : L}

theorem power_pain (n : ℕ) (δ : ℚ) : (power 2 n:ℚ)*δ=pain n δ := by
  unfold power pain
  split_ifs <;> simp_all

theorem power_pain' (n : ℕ) (δ : ℚ) : (power 3 n:ℚ)*δ=pain n δ := by
  unfold power pain
  split_ifs <;> simp_all

theorem near_basic (e : Signals v P x u j θ) (h : Near v x n θ δ) (hj : 6≤j)
    (hu : v.AtLeast (P.U0 u x) ((j+1)*θ)) (hb : P.b=0)
    (hp : Pick P (·=0) r y) (hr : r≠9) :
    v.AtLeast y (((j:ℚ)-r)*θ+liftAt r j*(1-θ)-power r n*δ) := by
  cases hp with
  | g2 =>
    refine (e.hu2 hj).relax ?_
    rw [power_pain']
    unfold liftAt;split_ifs <;> push_cast <;> linarith [h.pain_nn,h.hi]
  | g1 g₂ =>
    simp only [power_pain,show liftAt 2 j=0 by simp [liftAt]]
    push_cast
    exact (e.near_g1 h hj g₂ hb).relax (by linarith)
  | g0 g₂ g₁ =>
    rw [show power 1 n=2 from rfl,show liftAt 1 j=0 by simp [liftAt]]
    push_cast
    exact (e.near_g0 h hu g₂ g₁).relax (by linarith)
  | f4 g₂ _ _ =>
    have he : 0≤(power 4 n:ℚ)*δ := mul_nonneg (by positivity) h.nonneg
    by_cases hz : 7≤j
    · refine (e.simple4 h hz g₂).relax ?_
      rw [show liftAt 4 j=2 by simp [liftAt,hz]];push_cast;linarith
    refine e.ht4.relax ?_
    rw [show liftAt 4 j=0 by simp [liftAt,hz]];push_cast;linarith
  | f3 g₂ g₁ g₀ f₄ =>
    refine (e.near3 h hj g₂ g₁ g₀ f₄).relax ?_
    rw [power_pain']
    unfold liftAt;split_ifs <;> push_cast <;> linarith [h.hi]
  | f2 g₂ g₁ g₀ f₄ f₃ =>
    rw [power_pain,show liftAt 2 j=0 by simp [liftAt]]
    push_cast
    exact (e.near2 h hj g₂ g₁ g₀ f₄ f₃).relax (by linarith)
  | f1 g₂ g₁ g₀ f₄ f₃ f₂ =>
    simpa [power,liftAt] using e.near1 h hj g₂ g₁ g₀ f₄ f₃ f₂
  | f0 _ _ _ f₄ f₃ f₂ f₁ =>
    simpa [power,liftAt] using e.near0 h hj f₄ f₃ f₂ f₁
  | disc => exact (hr rfl).elim

theorem near_low (e : Signals v P x u j θ) (h : Near v x n θ δ)
    (hb : P.b=0) (hp : Pick P (·=0) 2 y) :
    v.AtLeast y (((j:ℚ)-2)*θ+((power 2 n:ℚ)-2)*(1-θ)-power 2 n*δ) := by
  have hs : 0≤(power 2 n:ℚ) := by positivity
  have he := mul_le_mul_of_nonneg_left h.cost hs
  cases hp with
  | g1 g₂ => exact (e.simple_g1 g₂ hb).relax (by linarith [h.hi])
  | f2 g₂ g₁ _ f₄ f₃ => exact (e.simple2 g₂ g₁ f₄ f₃).relax (by linarith)

theorem near_all (e : Signals v P x u j θ) (h : Near v x n θ δ)
    (hu : v.AtLeast (P.U0 u x) ((j+1)*θ)) (hb : P.b=0)
    (hp : Pick P (·=0) r y) (hy : v.AtLeast y 0) (s : ℕ) :
    v.AtLeast y (height r n j s*θ+gain r n j s*(1-θ)-power r n*δ) := by
  unfold height gain
  by_cases ha : active r n j s
  · rw [if_pos ha, if_pos ha]
    by_cases hj : 6≤j
    · rw [if_pos hj]
      exact near_basic e h hj hu hb hp ha.1
    rw [if_neg hj]
    have hr := (ha.2.resolve_left hj).1
    subst r
    push_cast
    exact near_low e h hb hp
  simp only [if_neg ha,zero_mul,add_zero,zero_sub]
  exact hy.relax (neg_nonpos.mpr (mul_nonneg (by positivity) h.nonneg))

variable {H : Form k} [CharP k 2130706433]

theorem hard3 (v : Gauge φ α) (hi : Function.Injective φ)
    (hn : Narrow H) (hc : Constraints α j (sample H β)) (hj : 7≤j)
    (hp : Pick (pull φ x (sample H β)) (·=0) 3 y)
    (hx : x≠0) (ho : v.ord x≤0) : v.AtLeast y (5*v.ord x+1) := by
  have hf := hn.deg_F (α:=α) β
  cases hp with
  | g2 =>
    have he := hc.first_g (by omega) hf (hn.deg_g2 β)
    simpa only [pull,Nat.cast_ofNat,Nat.cast_one] using
      v.eval_bound ((pow_one U).dvd.trans he) (hn.deg_g2 β) hx ho
  | f3 _ _ _ h₄ =>
    have he := v.eval_bound (hc.second_f (by omega) hf) hf hx ho
    simp only [pull] at h₄
    simp only [Packet.F,map_add,map_mul,leaf_C,h₄,mul_zero,add_zero,Nat.cast_ofNat] at he
    have ht := he.unmul ((map_ne_zero_iff _ hi).mpr (X_sub_C_ne_zero α))
    exact ht.relax (by rw [v.value_t];linarith)

theorem hard4 (v : Gauge φ α) (hn : Narrow H) (hz : ridge H=0)
    (hc : Constraints α j (sample H β)) (hj : 7≤j)
    (hp : Pick (pull φ x (sample H β)) (·=0) 4 y)
    (hx : x≠0) (ho : v.ord x≤0) : v.AtLeast y (3*v.ord x+2) := by
  have hg := hn.deg_G hz β
  cases hp with
  | f4 g₂ _ _ =>
    have he := v.eval_bound ((hc.second_g_prefix (by omega)).full (hg.trans_lt (by omega))) hg hx ho
    simp only [pull] at g₂
    simp only [Packet.G,map_add,map_mul,leaf_X,g₂,zero_add,Nat.cast_ofNat] at he
    exact (he.unmul hx).relax (by linarith)

theorem pole_all (v : Gauge φ α) (hi : Function.Injective φ) (hn : Narrow H) (hz : ridge H=0)
    (hc : Constraints α j (sample H β)) (hp : Pick (pull φ x (sample H β)) (·=0) r y)
    (n s : ℕ) (hy : v.AtLeast y (pad r n*v.ord x)) (hx : x≠0) (ho : v.ord x≤0) :
    v.AtLeast y (pad r n*v.ord x+gain r n j s) := by
  by_cases ht : gain r n j s≤0
  · exact hy.relax (by linarith)
  have hm : 7≤j ∧ (r=3 ∨ r=4) := by
    unfold gain at ht
    split at ht
    next he =>
      split at ht
      · unfold liftAt at ht;split_ifs at ht <;> simp_all
      next hj =>
        have hr := (he.2.resolve_left hj).1
        have hb : power r n≤2 := by
          rw [hr];change (if n≤2 then 0 else 1)≤2;split <;> decide
        exact (ht (sub_nonpos.mpr (by exact_mod_cast hb))).elim
    exact (ht le_rfl).elim
  obtain ⟨hj,h₃|h₄⟩ := hm
  · subst r
    have hh : active 3 n j s := ⟨by decide,Or.inl (by omega)⟩
    simpa [pad,gain,hh,liftAt,hj,show 6≤j by omega] using v.hard3 hi hn hc hj hp hx ho
  subst r
  have hh : active 4 n j s := ⟨by decide,Or.inl (by omega)⟩
  have hl : 3≤pad 4 n := by simp [pad];split <;> decide
  apply (v.hard4 hn hz hc hj hp hx ho).relax
  have hm : (3:ℚ)≤pad 4 n := by exact_mod_cast hl
  rw [gain,if_pos hh,if_pos (by omega : 6≤j),show liftAt 4 j=2 by simp [liftAt,hj]]
  push_cast;nlinarith

def coupled (D F : B₀) (r n : ℕ) := F*(derivative D)^power r n
def span (r n : ℕ) := pad r n+power r n*(n-1)

theorem fee_local (v : Gauge φ α) (hi : Function.Injective φ) (hn : Narrow H) (hz : ridge H=0)
    (hu : Aster71.Raw.index H=4) (hp : Aster71.DoubleCut.topPair H=1)
    (hh : Precision α β H j) (hd : D≠0) (he : leaf φ x D=0)
    (hv : vanish t₀ s D) (hf : F.natDegree≤pad r D.natDegree)
    (ha : (pull φ x (sample H β)).a=0) (hb : (pull φ x (sample H β)).b=0)
    (hw : Pick (pull φ x (sample H β)) (·=0) r (leaf φ x F)) :
    v.AtLeast (leaf φ x (coupled D F r D.natDegree))
      (v.fee (span r D.natDegree) (rate r D.natDegree j s) (gain r D.natDegree j s) x) := by
  have hc := constraints hu hp hh
  rw [coupled,map_mul,map_pow,fee]
  rcases v.classify hi hd he hv with ⟨hx,ho,hm,ht⟩|⟨ht,δ,h,hdv⟩
  · have h₀ : v.AtLeast (leaf φ x F) (pad r D.natDegree*v.ord x) :=
      by simpa using v.eval_bound (n:=0) (by simp) hf hx ho
    have h₁ := v.pole_all hi hn hz hc hw D.natDegree s h₀ hx ho
    apply (h₁.mul ((v.deriv_pole D hx ho).pow (power r D.natDegree))).relax
    rw [hm,ht,span];push_cast;linarith
  have hf₀ : v.AtLeast (leaf φ x F) 0 := by
    have hz : vanish t₀ 0 F := by intro i; simp
    simpa using v.eval_order' hz h.order h.lo.le h.hi
  have hh' := v.strong_u0 hu hp hh h.order h.lo.le h.hi ha hb
  have h₁ := near_all (v.signals hi hn hz hc h.order h.lo.le h.hi) h hh' hb hw hf₀ s
  apply (h₁.mul (hdv.pow (power r D.natDegree))).relax
  rw [ht,rate];linarith

end Gauge
end Scalar7109.Plane
end
end ScalarCharge

section ScalarSelection
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Scalar7109.Plane
open Aster71 Aster71.Contact Polynomial Finset
open scoped Classical
variable {k L : Type} [Field k] [Field L] {α β : k}
local notation "R₀" => Polynomial k
local notation "B₀" => Polynomial (Polynomial k)
variable {φ : Polynomial k →+* L} {x y z : L} {a b c θ δ : ℚ} {i j m n s t p w r : ℕ}
variable {D F G W : Polynomial (Polynomial k)} {v : Gauge φ α}
variable {H : Form k} {d l ϵ Δ : ℕ}
local notation "t₀" => localX α
local notation "U" => C (localX α)
local notation "x₀" => Polynomial.X (R:=Polynomial k)

def axis (i : ℕ) : Shape := Finsupp.single 0 i
theorem axis_at (i : ℕ) : axis i 0 = i := by simp [axis]
theorem axis_deg (i : ℕ) : (axis i).degree = i := by
  rw [deg_eq];simp [axis]
theorem up_coeff (F : B₀) (x : Shape) :
    (up F).coeff x = if axis (x 0)=x then F.coeff (x 0) else 0 := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,MvPolynomial.coeff_add,hp,hq,coeff_add];split <;> simp
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,up,map_mul,map_pow,aeval_X,aeval_C,
      MvPolynomial.algebraMap_eq,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X_pow,
      coeff_C_mul_X_pow]
    by_cases he : axis n=x
    · subst x; simp [axis_at,axis]
    rw [if_neg (show ¬Finsupp.single (0:Fin 4) n=x from he),mul_zero]
    by_cases hi : n=x 0
    · subst n;rw [if_neg he]
    simp [hi,Ne.symm hi]

theorem up_axis (F : B₀) (n : ℕ) : (up F).coeff (axis n)=F.coeff n := by
  rw [up_coeff,axis_at,if_pos rfl]

theorem up_ne (hf : F≠0) : up F≠0 := by
  intro he
  apply hf
  apply Polynomial.ext;intro n
  rw [←up_axis,he];simp

def alt (F : B₀) := Raw.altitude 131071 (up F)

theorem alt_le : alt F ≤ m ↔ high 131071 m F := by
  rw [alt,Raw.altitude_iff]
  constructor
  · intro h i hi
    have he := h (axis i) (MvPolynomial.mem_support_iff.mpr (by rwa [up_axis]))
    rwa [axis_deg,up_axis] at he
  intro h x hx
  have hn := MvPolynomial.mem_support_iff.mp hx
  rw [up_coeff] at hn
  split at hn
  next he =>
    have hd : x.degree=x 0 := (congrArg (fun t : Shape => t.degree) he).symm.trans (axis_deg _)
    rw [up_coeff,if_pos he,hd]
    exact h _ hn
  exact (hn rfl).elim

theorem alt_mul (hd : D≠0) (hf : F≠0) : alt (D*F) = alt D+alt F := by
  unfold alt;rw [map_mul,Raw.altitude_mul (up_ne hd) (up_ne hf)]
theorem alt_lower (hd : D≠0) : 131071*D.natDegree ≤ alt D := by
  have hh := alt_le.mp (le_refl (alt D)) D.natDegree (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hd)
  omega
theorem alt_zero : alt (0:B₀)=0 := by
  apply Nat.eq_zero_of_le_zero; apply alt_le.mpr;intro i hi;simp at hi

theorem high.mul (hf : high 131071 m F) (hg : high 131071 n G) : high 131071 (m+n) (F*G) := by
  apply alt_le.mp
  by_cases he : F*G=0
  · rw [he,alt_zero];omega
  rw [alt_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he)]
  exact Nat.add_le_add (alt_le.mpr hf) (alt_le.mpr hg)

theorem high.one (m : ℕ) : high 131071 m (1:B₀) := by
  intro i hi
  by_cases h : i=0
  · subst i;simp
  exact (hi (coeff_eq_zero_of_natDegree_lt (by rw [natDegree_one];omega))).elim

theorem high.pow (hf : high 131071 m F) (q : ℕ) : high 131071 (q*m) (F^q) := by
  induction q with
  | zero => rw [pow_zero];exact high.one _
  | succ q ih => rw [pow_succ,add_mul,one_mul];exact ih.mul hf

theorem high.add (hf : high 131071 m F) (hg : high 131071 m G) : high 131071 m (F+G) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases he : F.coeff i=0
  · rw [he,zero_add] at hi ⊢; exact hg _ hi
  by_cases hh : G.coeff i=0
  · rw [hh,add_zero];exact hf _ he
  exact (Nat.add_le_add_right (natDegree_add_le ..) _).trans (by have := hf _ he; have := hg _ hh;omega)

theorem high.deriv (hf : high 131071 m F) :
    high 131071 (m-131071) (derivative F) := by
  intro i hi
  rw [coeff_derivative] at hi ⊢
  refine (Nat.add_le_add_right natDegree_mul_le _).trans ?_
  have hh := hf _ (left_ne_zero_of_mul hi)
  have hz : ((i:R₀)+1).natDegree=0 := by
    rw [←map_natCast (C (R:=k)),←map_one (C (R:=k)),←map_add,natDegree_C]
  rw [hz];omega

theorem alt_dvd (hf : F≠0) (hd : D ∣ F) : alt D≤alt F := by
  obtain ⟨g,rfl⟩ := hd
  rw [alt_mul (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)];omega

theorem high.mono (h : high d m F) (hh : m≤n) : high d n F := fun i hi => (h i hi).trans hh

theorem high.monom (p : R₀) (i : ℕ) :
    high 131071 (p.natDegree+131071*i) (C p*x₀^i) := by
  intro l hl
  rw [coeff_C_mul_X_pow] at hl ⊢
  split at hl
  next he => rw [if_pos he,he]
  exact (hl rfl).elim

theorem shrink [CharP k 2130706433] (hh : Raw.altitude 131071 H=1310710+Δ) (hn : Narrow H) (hz : ridge H=0)
    (hd : D≠0) (hk : D.natDegree≤4) (hg : D ∣ band H 2 1 0) :
    ∃ F : B₀,D ∣ F-band H 4 0 0 ∧ F.natDegree≤3 ∧ high 131071 (786426+Δ) F := by
  obtain ⟨Q,hQ⟩ := hg
  have hm := hn.g2
  rw [hQ] at hm
  have hq : Q.natDegree≤5-D.natDegree := by
    by_cases h : Q=0
    · rw [h,natDegree_zero];omega
    rw [natDegree_mul hd h] at hm
    omega
  let c := Q.coeff (5-D.natDegree)
  let R := C c*x₀^(4-D.natDegree)
  have hr : R.natDegree≤4-D.natDegree := natDegree_C_mul_X_pow_le ..
  have hs : (D*R).natDegree≤4 := natDegree_mul_le.trans (by omega)
  refine ⟨band H 4 0 0+D*R,by rw [add_sub_cancel_left];exact dvd_mul_right ..,?_,?_⟩
  · apply narrow_degree (natDegree_add_le_of_degree_le hn.f4 hs)
    have hc : (D*R).coeff 4=(band H 2 1 0).coeff 5 := by
      rw [hQ,show 5=D.natDegree+(5-D.natDegree) by omega,
        coeff_mul_add_eq_of_natDegree_le le_rfl hq]
      have he := coeff_mul_add_eq_of_natDegree_le (le_refl D.natDegree) hr
      rw [show D.natDegree+(4-D.natDegree)=4 by omega] at he
      rw [he]
      simp [R,c,coeff_C_mul_X_pow]
    rw [coeff_add,hc,add_comm]
    exact hz
  refine (show high 131071 (786426+Δ) (band H 4 0 0) from band_high hh.le).add ?_
  by_cases he : c=0
  · simp [R,he,high]
  have hQ' : Q≠0 := by intro h;apply he;rw [show c=Q.coeff (5-D.natDegree) from rfl,h,coeff_zero]
  have hA := alt_le.mpr (show high 131071 (917497+Δ) (band H 2 1 0) from band_high hh.le)
  rw [hQ,alt_mul hd hQ'] at hA
  have ht := alt_le.mp (le_refl (alt Q)) _ he
  refine ((alt_le.mp (le_refl (alt D))).mul (high.monom c (4-D.natDegree))).mono ?_
  unfold c;omega

theorem unit_level {V : Form k} (h : IsUnit V) : Raw.altitude 131071 V=0 := by
  obtain ⟨R,hR⟩ := h.exists_right_inv
  have hn : V*R≠0 := by rw [hR];exact one_ne_zero
  have he : Raw.altitude 131071 (1:Form k) ≤ 0 := by
    have hx := alt_le.mpr (high.one (k:=k) 0)
    rwa [alt,map_one] at hx
  rw [←hR,Raw.altitude_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
  omega

theorem not_all (hp : Prime H) (hd : D≠0) (hn : D.natDegree≠0)
    (hh : alt D < Raw.altitude 131071 H) : ¬up D∣H := by
  rintro ⟨V,hV⟩
  rcases hp.irreducible.isUnit_or_isUnit hV with h|h
  · have he : alt D=0 := unit_level h
    have := alt_lower hd;omega
  rw [hV,Raw.altitude_mul (up_ne hd) h.ne_zero,unit_level h] at hh
  unfold alt at hh;omega

def deck (H : Form k) : Packet B₀ :=
  ⟨band H 0 0 0, band H 1 0 0, band H 2 0 0, band H 3 0 0, band H 4 0 0, band H 0 1 0, band H 1 1 0, band H 2 1 0, band H 0 0 1, band H 1 0 1⟩

theorem pick_some (hu : Raw.index H=4) (hp : DoubleCut.topPair H=1) (ha : D∣band H 0 0 1)
    (hb : D∣band H 1 0 1) (hv : ¬up D∣H) :
    ∃ r W, r≤4 ∧ Pick (deck H) (D ∣ ·) r W ∧ ¬D∣W := by
  by_cases hg2 : D ∣ band H 2 1 0
  case neg => exact ⟨3,_,by decide,.g2 ,hg2⟩
  by_cases hg1 : D ∣ band H 1 1 0
  case neg => exact ⟨2,_,by decide,.g1 hg2,hg1⟩
  by_cases hg0 : D ∣ band H 0 1 0
  case neg => exact ⟨1,_,by decide,.g0 hg2 hg1,hg0⟩
  by_cases hf4 : D ∣ band H 4 0 0
  case neg => exact ⟨4,_,by decide,.f4 hg2 hg1 hg0,hf4⟩
  by_cases hf3 : D ∣ band H 3 0 0
  case neg => exact ⟨3,_,by decide,.f3 hg2 hg1 hg0 hf4,hf3⟩
  by_cases hf2 : D ∣ band H 2 0 0
  case neg => exact ⟨2,_,by decide,.f2 hg2 hg1 hg0 hf4 hf3,hf2⟩
  by_cases hf1 : D ∣ band H 1 0 0
  case neg => exact ⟨1,_,by decide,.f1 hg2 hg1 hg0 hf4 hf3 hf2,hf1⟩
  by_cases hf0 : D ∣ band H 0 0 0
  case neg => exact ⟨0,_,by decide,.f0 hg2 hg1 hg0 hf4 hf3 hf2 hf1,hf0⟩
  exfalso;apply hv
  rw [expansion hu hp]
  repeat' apply dvd_add
  · exact (map_dvd up hf0)
  · exact (dvd_mul_of_dvd_left (map_dvd up hf1) _)
  · exact (dvd_mul_of_dvd_left (map_dvd up hf2) _)
  · exact (dvd_mul_of_dvd_left (map_dvd up hf3) _)
  · exact (dvd_mul_of_dvd_left (map_dvd up hf4) _)
  · exact (dvd_mul_of_dvd_left (map_dvd up hg0) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (map_dvd up hg1) _) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (map_dvd up hg2) _) _)
  · exact (dvd_mul_of_dvd_left (map_dvd up ha) _)
  · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (map_dvd up hb) _) _)

def limit (r Δ : ℕ) := if r=9 then 0 else 131071*(10-r)+Δ

structure Chosen (H : Form k) (D : B₀) (Δ r : ℕ) (F : B₀) : Prop where
  sector : (D.natDegree≤5 ∧ r≤4) ∨ (6≤D.natDegree ∧ r=9)
  lift : ∃ W,Pick (deck H) (D ∣ ·) r W ∧ D ∣ F-W
  apart : ¬D∣F
  degree : F.natDegree≤pad r D.natDegree
  size : high 131071 (limit r Δ) F

theorem choice [CharP k 2130706433] (hb : H.totalDegree=10)
    (hh : Raw.altitude 131071 H=1310710+Δ) (hn : Narrow H) (hz : ridge H=0)
    (hd : D≠0) (hk : D.natDegree≤5) (hp : Pick (deck H) (D ∣ ·) r W)
    (hr : r≤4) (hw : ¬D ∣ W) : ∃ F,Chosen H D Δ r F := by
  have h : ∀ (hh : W.natDegree≤pad r D.natDegree), high 131071 (limit r Δ) W → ∃ F,Chosen H D Δ r F :=
    fun hl hs => ⟨W,.inl ⟨hk,hr⟩,⟨W,hp,by simp⟩,hw,hl,hs⟩
  cases hp with
  | g2 => exact h hn.g2 (band_high (i:=2) (j:=1) (l:=0) hh.le)
  | g1 => exact h (band_degree (i:=1) (j:=1) (l:=0) hb) (band_high (i:=1) (j:=1) (l:=0) hh.le)
  | g0 => exact h (band_degree (i:=0) (j:=1) (l:=0) hb) (band_high (i:=0) (j:=1) (l:=0) hh.le)
  | f4 hg hg₁ hg₀ =>
    by_cases hl : D.natDegree≤4
    case neg =>
      refine h ?_ (band_high (i:=4) (j:=0) (l:=0) hh.le)
      simpa [pad,hl,deck] using hn.f4
    obtain ⟨F,hF,h₁,h₂⟩ := shrink hh hn hz hd hl hg
    refine ⟨F,.inl ⟨hk,hr⟩,?_,?_,by simpa [pad,hl] using h₁,h₂⟩
    · exact ⟨_,.f4 hg hg₁ hg₀,hF⟩
    intro h
    exact hw ((dvd_sub_right h).mp hF)
  | f3 => exact h hn.f3 (band_high (i:=3) (j:=0) (l:=0) hh.le)
  | f2 => exact h (band_degree (i:=2) (j:=0) (l:=0) hb) (band_high (i:=2) (j:=0) (l:=0) hh.le)
  | f1 => exact h (band_degree (i:=1) (j:=0) (l:=0) hb) (band_high (i:=1) (j:=0) (l:=0) hh.le)
  | f0 => exact h (band_degree (i:=0) (j:=0) (l:=0) hb) (band_high (i:=0) (j:=0) (l:=0) hh.le)

  | disc => omega

theorem select [CharP k 2130706433] (hH : Prime H) (hb : H.totalDegree=10)
    (hu : Raw.index H=4) (hp : DoubleCut.topPair H=1) (hder : MvPolynomial.pderiv 3 H≠0)
    (hh : Raw.altitude 131071 H=1310710+Δ) (hn : Narrow H) (hz : ridge H=0)
    (hd : Prime D) (hk : D.natDegree≠0) (ha : D∣band H 0 0 1) (hb' : D∣band H 1 0 1) :
    alt D≤1179639+Δ ∧ ∃ r F,Chosen H D Δ r F := by
  have ht : alt D≤1179639+Δ := by
    by_cases h : band H 0 0 1=0
    · have h' : band H 1 0 1≠0 := by
        intro he;apply hder;rw [separant hu hp,h,he,map_zero,zero_mul,add_zero]
      exact (alt_dvd h' hb').trans ((alt_le.mpr (band_high hh.le)).trans
        (by omega : 131071*(10-(1+0+1))+Δ≤1179639+Δ))
    exact (alt_dvd h ha).trans (alt_le.mpr (band_high hh.le))
  refine ⟨ht,?_⟩
  by_cases hc : D.natDegree≤5
  · obtain ⟨r,W,hr,hw,he⟩ := pick_some hu hp ha hb' (not_all hH hd.ne_zero hk (by omega))
    exact ⟨r,choice hb hh hn hz hd.ne_zero hc hw hr he⟩
  exact ⟨9,1,.inr ⟨by omega,rfl⟩,⟨1,.disc,by simp⟩,
    fun h => hd.not_unit (isUnit_of_dvd_one h),by simp [pad],high.one _⟩

open Gauge

def through (φ : R₀ →+* L) (x : L) (β : k) (F : B₀) :=
  leaf φ x (taylor (C β) F)

theorem through_dvd (he : through φ x β D=0) (hf : D∣F) :
    through φ x β F=0 := by
  apply leaf_dvd _ he
  obtain ⟨q,rfl⟩ := hf
  rw [taylor_mul]
  exact dvd_mul_right ..

theorem Chosen.project (h : Chosen H D Δ r F) (he : through φ x β D=0) :
    Pick (pull φ x (sample H β)) (·=0) r (through φ x β F) := by
  obtain ⟨W,hp,hw⟩ := h.lift
  have hh := through_dvd he hw
  rw [through,map_sub,map_sub,sub_eq_zero] at hh
  rw [through,hh]
  cases hp with
  | g2  => exact .g2 
  | g1 v0 => exact .g1 (through_dvd he v0)
  | g0 v0 v1 => exact .g0 (through_dvd he v0) (through_dvd he v1)
  | f4 v0 v1 v2 => exact .f4 (through_dvd he v0) (through_dvd he v1) (through_dvd he v2)
  | f3 v0 v1 v2 v3 => exact .f3 (through_dvd he v0) (through_dvd he v1) (through_dvd he v2) (through_dvd he v3)
  | f2 v0 v1 v2 v3 v4 => exact .f2 (through_dvd he v0) (through_dvd he v1) (through_dvd he v2) (through_dvd he v3) (through_dvd he v4)
  | f1 v0 v1 v2 v3 v4 v5 => exact .f1 (through_dvd he v0) (through_dvd he v1) (through_dvd he v2) (through_dvd he v3) (through_dvd he v4) (through_dvd he v5)
  | f0 v0 v1 v2 v3 v4 v5 v6 => exact .f0 (through_dvd he v0) (through_dvd he v1) (through_dvd he v2) (through_dvd he v3) (through_dvd he v4) (through_dvd he v5) (through_dvd he v6)

  | disc => simpa only [taylor_one,map_one] using (Pick.disc (P:=pull φ x (sample H β)) (accept:=(·=0)))

end Scalar7109.Plane
end
end ScalarSelection

section ScalarAccount
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Scalar7109.Plane
open Aster71 Aster71.Contact Polynomial Finset
open scoped Classical
variable {k L : Type} [Field k] [Field L] {α β : k}
local notation "R₀" => Polynomial k
local notation "B₀" => Polynomial (Polynomial k)
variable {φ : Polynomial k →+* L} {x y z : L} {a b c θ δ : ℚ} {i j m n s t p w r : ℕ}
variable {D F G W : Polynomial (Polynomial k)} {v : Gauge φ α}
variable {H : Form k} {d l ϵ Δ : ℕ}
local notation "t₀" => localX α
local notation "U" => C (localX α)
local notation "x₀" => Polynomial.X (R:=Polynomial k)

theorem no_vertical (hd : Prime D) (hk : D.natDegree≠0) (α : k) :
    ¬ C (localX α) ∣ D := by
  intro h
  have hn : ¬IsUnit (C (localX α)) := fun hu => not_isUnit_X_sub_C α (isUnit_C.mp hu)
  have he := (hd.irreducible.dvd_iff.mp h).resolve_left hn
  have hz : D ∣ C (localX α) := he.dvd
  have hu := natDegree_le_of_dvd hz (C_ne_zero.mpr (X_sub_C_ne_zero _))
  rw [natDegree_C] at hu
  omega

theorem shift_strip (t : R₀) (h : ¬ C t ∣ D) (β : k) :
    ¬ C t ∣ taylor (C β) D := by
  rintro ⟨P,hP⟩
  have he := congrArg (taylor (-C β)) hP
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at he
  exact h ⟨_,he⟩

theorem order_exists (hd : Prime D) (hk : D.natDegree≠0) (α β : k) :
    ∃ s : ℕ,s≤D.natDegree ∧ vanish (localX α) s (taylor (C β) D) ∧ ¬vanish (localX α) (s+1) (taylor (C β) D) := by
  let P := fun q => ¬vanish (localX α) (q+1) (taylor (C β) D)
  have he : P D.natDegree := fun h => no_vertical hd hk α (vertical (f:=D) (q:=D.natDegree+1) (C β) h (Nat.lt_succ_self _))
  have hh : ∃ q,P q := ⟨_,he⟩
  refine ⟨Nat.find hh,Nat.find_min' hh he,?_,Nat.find_spec hh⟩
  by_cases hn : Nat.find hh=0
  · rw [hn];intro i;simp
  have h := Nat.find_min hh (by omega : Nat.find hh - 1 < Nat.find hh)
  unfold P at h
  rwa [not_not,Nat.sub_add_cancel (by omega)] at h

local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)

theorem up_tube (D : B₀) (α β : k) :
    tube α β (up D)=Polynomial.eval₂ cc (lead α) (taylor (C β) D) := by
  induction D using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,eval₂_add]
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial,taylor_mul,taylor_C,taylor_pow,taylor_X]
    simp [eval₂_pow,up,MvPolynomial.algebraMap_eq,tube_C,tube_X,add_comm]

theorem lead_line (α : k) : lineX α ∣ lead α := by
  refine ⟨xx 0+lineX α*xx 1+lineX α^2*xx 2+lineX α^3*xx 3,?_⟩
  unfold lead;ring

theorem exact_order (h : vanish t₀ s (taylor (C β) D))
    (hn : ¬vanish t₀ (s+1) (taylor (C β) D)) :
    Precision α β (up D) s := by
  constructor
  · rw [up_tube,eval₂_eq_sum,Polynomial.sum]
    refine Finset.dvd_sum fun i _ => ?_
    have hx : lineX α^(s-i) ∣ cc ((taylor (C β) D).coeff i) := by
      rw [lineX,←map_pow]
      exact map_dvd cc (h i)
    refine (pow_dvd_pow _ (by omega : s≤s-i+i)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul hx (pow_dvd_pow_of_dvd (lead_line α) i)
  intro he
  have hh := flat_order he
  rw [flat_up] at hh
  exact hn (scaled_order hh)

theorem divides_partial (hu : Raw.index H=4) (hp : DoubleCut.topPair H=1)
    (ha : D ∣ band H 0 0 1) (hb : D ∣ band H 1 0 1) : up D ∣ MvPolynomial.pderiv 3 H := by
  rw [separant hu hp]
  exact dvd_add (map_dvd up ha) (dvd_mul_of_dvd_left (map_dvd up hb) _)

open Gauge
variable [CharP k 2130706433]

theorem derivative_ne (hd : D≠0) (hk : D.natDegree≠0) (hl : D.natDegree≤9) :
    derivative D≠0 := by
  have hh : (D.natDegree:k)≠0 := (CharP.cast_eq_zero_iff k 2130706433 D.natDegree).not.mpr
    (fun h => (by omega : D.natDegree < 2130706433).not_ge (Nat.le_of_dvd (by omega) h))
  have hm : (D.natDegree:R₀)≠0 := by rw [←map_natCast (C (R:=k))];exact C_ne_zero.mpr hh
  intro he
  have hx := congrArg (fun q : B₀ => q.coeff (D.natDegree-1)) he
  rw [coeff_derivative,coeff_zero,Nat.sub_add_cancel (by omega),coeff_natDegree,
    ←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)] at hx
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hd) hm hx

theorem Chosen.degree_joint (h : Chosen H D Δ r F) :
    (coupled D F r D.natDegree).natDegree ≤ span r D.natDegree := by
  refine natDegree_mul_le.trans (Nat.add_le_add h.degree ?_)
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_derivative_le _))

theorem Chosen.nonzero (h : Chosen H D Δ r F)
    (hd : Prime D) (hk : D.natDegree≠0) (hl : D.natDegree≤9) :
    resultant D (coupled D F r D.natDegree) D.natDegree (span r D.natDegree) ≠ 0 := by
  have hn : ¬D ∣ derivative D := fun h =>
    (natDegree_derivative_lt hk).not_ge (natDegree_le_of_dvd h (derivative_ne hd.ne_zero hk hl))
  have hm : ¬D∣coupled D F r D.natDegree := fun hg =>
    hn (hd.dvd_of_dvd_pow ((hd.dvd_or_dvd hg).resolve_left h.apart))
  refine padded_ne (by omega) (fun he => hm (by rw [he];exact dvd_zero _))
    ?_ le_rfl h.degree_joint (Or.inl rfl)
  intro Q hQ _ hv hw
  exact hm ((hQ.irreducible.associated_of_dvd hd.irreducible hv).symm.dvd.trans hw)

def budget (r n Δ ϵ : ℕ) := n*limit r Δ + pad r n*ϵ + power r n*(131071*n*(n-1)+(n+(n-1))*ϵ)

theorem Chosen.cost (h : Chosen H D Δ r F) (ht : alt D=131071*D.natDegree+ϵ)
    (hk : D.natDegree≠0) :
    (resultant D (coupled D F r D.natDegree) D.natDegree (span r D.natDegree)).natDegree ≤
    budget r D.natDegree Δ ϵ := by
  have hd := alt_le.mp ht.le
  refine degree_cap hd (h.size.mul (hd.deriv.pow (power r D.natDegree))) ?_
  rw [show 131071*D.natDegree+ϵ-131071=131071*(D.natDegree-1)+ϵ by omega]
  unfold budget span
  exact le_of_eq (by ring)


theorem Chosen.local_sum [IsAlgClosed L] (v : Gauge φ α) (hi : Function.Injective φ)
    (h : Chosen H D Δ r F) (hn : Narrow H) (hz : ridge H=0)
    (hu : Raw.index H=4) (hp : DoubleCut.topPair H=1) (hh : Precision α β H j)
    (hd : Prime D) (hk : D.natDegree≠0) (hl : D.natDegree≤9)
    (ha : D∣band H 0 0 1) (hb : D∣band H 1 0 1)
    (hs : s≤D.natDegree) (hv : vanish t₀ s (taylor (C β) D))
    (hnext : ¬vanish t₀ (s+1) (taylor (C β) D)) :
    t₀^toll r D.natDegree j s ∣ resultant D (coupled D F r D.natDegree) D.natDegree (span r D.natDegree) := by
  let A := taylor (C β) D
  let B := taylor (C β) (coupled D F r D.natDegree)
  have he : A.natDegree=D.natDegree := natDegree_taylor _ _
  have hB : B.natDegree≤span r D.natDegree := by
    unfold B;rw [natDegree_taylor];exact h.degree_joint
  have hA := shift_strip _ (no_vertical hd hk α) β
  have hne : A≠0 := fun hg => hA (show C t₀ ∣ A from hg ▸ dvd_zero _)
  have heq : resultant A B A.natDegree (span r D.natDegree) =
      resultant D (coupled D F r D.natDegree) D.natDegree (span r D.natDegree) := by
    rw [he]
    exact det_shift le_rfl h.degree_joint (Or.inl rfl) _
  have hr := h.nonzero hd hk hl
  rw [←heq] at hr ⊢
  apply (le_rootMultiplicity_iff hr).mp
  have ht := v.lower_resultant (a:=rate r D.natDegree j s) (b:=gain r D.natDegree j s)
    hi hA hv hnext hB hr
  have hf : (taylor (C β) F).natDegree ≤ pad r A.natDegree := by
    rw [he,natDegree_taylor];exact h.degree
  have hs' : r≤4 ∨ r=9 := h.sector.imp (fun hh => hh.2) (fun hh => hh.2)
  suffices (toll r D.natDegree j s:ℚ) ≤
      (rootMultiplicity α (resultant A B A.natDegree (span r D.natDegree)):ℚ) by exact_mod_cast this
  rw [total hs hs',←he]
  rw [←he] at ht
  apply ht
  intro x hx
  have hw : through φ x β D=0 := (leaf_eq φ x A).trans hx
  have hc := v.fee_local (x:=x) hi hn hz hu hp hh hne hw hv hf
    (through_dvd hw ha) (through_dvd hw hb) (h.project hw)
  have hδ : B=coupled A (taylor (C β) F) r A.natDegree := by
    unfold B coupled
    rw [taylor_mul,taylor_pow,taylor_derivative,he]
  rw [←hδ,leaf_eq] at hc
  exact hc

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem Chosen.aggregate (hi : Function.Injective pin)
    (h : Chosen H D Δ r F) (hn : Narrow H) (hz : ridge H=0)
    (hu : Raw.index H=4) (hp : DoubleCut.topPair H=1)
    (hh : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hd : Prime D) (hk : D.natDegree≠0) (hl : D.natDegree≤9)
    (ha : D∣band H 0 0 1) (hb : D∣band H 1 0 1)
    (ht : alt D=131071*D.natDegree+ϵ) :
    ∃ σ : ι → ℕ,(∀ i,σ i ≤ D.natDegree) ∧ (∀ i,Precision (pin i) (msg i) (up D) (σ i)) ∧
      (∑ i,toll r D.natDegree (μ i) (σ i)) ≤ budget r D.natDegree Δ ϵ := by
  choose σ hs hv hnext using fun i => order_exists hd hk (pin i) (msg i)
  refine ⟨σ,hs,fun i => exact_order (hv i) (hnext i),?_⟩
  refine le_trans ?_ (h.cost ht hk)
  refine roots_bound (J:=univ) (μ:=fun i => toll r D.natDegree (μ i) (σ i)) hi
    (h.nonzero hd hk hl) ?_
  intro i _
  let L' := AlgebraicClosure (FractionRing (Polynomial k))
  obtain ⟨v⟩ := Gauge.construct k L' (pin i)
  exact h.local_sum v Gauge.inj hn hz hu hp (hh i) hd hk hl ha hb (hs i) (hv i) (hnext i)

end Scalar7109.Plane
end
end ScalarAccount

section ScalarSchedule
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Scalar7109.Window
open Scalar7109.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
open Four Plane
variable {a b d e i j l m n p q u w y L δ r x h ϵ Δ R : ℕ}
variable {zCap P G U f c M : ℕ}

def edge (r n : ℕ) := pad r n+power r n*(n+(n-1))
def reach (n : ℕ) := 131071*(9-n)+71739
def priceAt (δ h ϵ : ℕ) := δ+h*ϵ
def grant (n ϵ : ℕ) := 131071*n+ϵ

theorem budget_ineq (hl : Δ≤l) : budget r n Δ ϵ ≤ budget r n l 0 + edge r n*ϵ := by
  have hx : Plane.limit r Δ ≤ Plane.limit r l := by unfold Plane.limit;split <;> omega
  unfold budget edge
  calc
    _ ≤ n*Plane.limit r l + pad r n*ϵ + power r n*(131071*n*(n-1)+(n+(n-1))*ϵ) := by
      gcongr
    _ = _ := by ring

def boxTest (n r i l a w zCap P y m e c U f δ h : ℕ) :=
  let gate := fun t g => Four.volumeTest a w zCap P y 12 1
    (allowance (1310710+t) m e c (grant n g)) (1310710+t) (priceAt δ h g)
  decide ((131071≤178344 ∧ e*(1310710+l+178344-131071)+(1310710+l)≤m*178344) ∧
    131071*a≤allowance (1310710+l) m e c (grant n 0) ∧ (a≤170000 ∧ w≤73500) ∧ c≤e ∧
    262144*U+budget r n l 0*f≤262144*δ ∧ edge r n*f≤262144*h) &&
  tilt a w zCap P y 12 1 m e c U f (m+c*n) (fun _ => n) (toll r n) &&
  gate i 0 && gate i (reach n) && gate l 0 && gate l (reach n)

def covered (n r Δ ϵ : ℕ) :=
  roomFor (grant n ϵ) (budget r n Δ ϵ) (1310710+Δ) (fun _ => n) (toll r n)

theorem box_sound
    (hcheck : boxTest n r i l a w zCap P y m e c U f δ h=true)
    (hi : i≤Δ) (hl : Δ≤l) (hg : ϵ≤reach n) : covered n r Δ ϵ := by
  simp only [boxTest,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨ht,hd,hb,he,h₀,h₁⟩,hm⟩,ha⟩,ha'⟩,hz⟩,hz'⟩ := hcheck
  change allowed 131071 (1310710+l) m e at ht
  have low (t g : ℕ) (hT : t≤l) : 131071*a≤allowance (1310710+t) m e c (grant n g) := by
    apply hd.trans
    apply Nat.add_le_add
    · exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (by omega)) _
    exact Nat.mul_le_mul_left _ (by unfold grant;omega)
  have floor' (t g : ℕ) (hT : t≤l) : 1310710+t≤allowance (1310710+t) m e c (grant n g) :=
    (ht.mono (by omega : 1310710+t≤1310710+l)).limit.trans (Nat.le_add_right _ _)
  have step (t : ℕ) (hT : t≤l)
      (hx : Four.volumeTest a w zCap P y 12 1 (allowance (1310710+t) m e c (grant n 0))
          (1310710+t) (priceAt δ h 0)=true)
      (hy : Four.volumeTest a w zCap P y 12 1 (allowance (1310710+t) m e c (grant n (reach n)))
          (1310710+t) (priceAt δ h (reach n))=true) :
      Four.advantage a w zCap P y 12 1 (allowance (1310710+t) m e c (grant n ϵ))
        (1310710+t) (priceAt δ h ϵ) := by
    obtain ⟨p,q,hp,ht'⟩ := weights (Nat.zero_le _) hg
    have hw : OnLine p q (grant n 0) (grant n ϵ) (grant n (reach n)) :=
      (OnLine.fixed p q (131071*n)).add ht'
    have hn := (OnLine.fixed p q (m*178344-e*(1310710+t+178344-131071))).add (hw.scale c)
    have hh := hn.sub (OnLine.fixed p q (1310710+t)) (floor' t 0 hT) (floor' t ϵ hT)
      (floor' t (reach n) hT)
    have hu := (((OnLine.fixed p q δ).add (ht'.scale h)).scale 262144).below.add
      (hh.pairHi (a-10) (w-4) (zCap-1) (P-1) (a+w-y-12) 131071)
    exact hu.strict (hn.pairEq (w:=w) zCap P (a+w-y) (low _ _ hT) (low _ _ hT) (low _ _ hT)) hp
      (Four.volume_sound hx) (Four.volume_sound hy)
  have hi' : 1310710+i≤1310710+Δ := by omega
  have hl' : 1310710+Δ≤1310710+l := by omega
  refine ⟨a,w,zCap,P,y,m,e,c,U,f,m+c*n,priceAt δ h ϵ,hm,?_,hb,he,?_,(ht.mono hl').fee⟩
  · obtain ⟨p,q,hp,hg'⟩ := weights hi' hl'
    have hn := (hg'.limits (OnLine.fixed p q 131071) (ht.mono (hi'.trans hl')) (ht.mono hl') ht).add
      (OnLine.fixed p q (c*grant n ϵ))
    have hh := hn.sub hg' (floor' i ϵ (hi.trans hl)) (floor' Δ ϵ hl) (floor' l ϵ le_rfl)
    have hu := (OnLine.fixed p q (262144*priceAt δ h ϵ)).below.add
      (hh.pairHi (a-10) (w-4) (zCap-1) (P-1) (a+w-y-12) 131071)
    exact hu.strict (hn.pairEq (w:=w) zCap P (a+w-y) (low _ _ (hi.trans hl)) (low _ _ hl)
      (low _ _ le_rfl)) hp (step i (hi.trans hl) ha ha') (step l le_rfl hz hz')
  calc
    _ ≤ 262144*U+(budget r n l 0+edge r n*ϵ)*f := Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (budget_ineq hl)) _
    _ = (262144*U+budget r n l 0*f)+edge r n*f*ϵ := by ring
    _ ≤ 262144*δ+262144*h*ϵ := Nat.add_le_add h₀ (Nat.mul_le_mul_right _ h₁)
    _ = _ := by unfold priceAt;ring

set_option maxHeartbeats 90000000 in
theorem corner_1_0_0 (hi : 0≤Δ) (hl : Δ≤5660) (hg : ϵ≤reach 1) :
    covered 1 0 Δ ϵ := by
  exact box_sound (a:=162345) (w:=72582) (zCap:=20243) (P:=34300) (y:=27543) (m:=150548)
    (e:=4214) (c:=1392) (U:=12766971572183081201) (f:=30504736469781616) (δ:=12920152724323608644) (h:=1629128687199) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_0_1 (hi : 5661≤Δ) (hl : Δ≤13497) (hg : ϵ≤reach 1) :
    covered 1 0 Δ ϵ := by
  exact box_sound (a:=130308) (w:=58717) (zCap:=16756) (P:=27245) (y:=20882) (m:=121234)
    (e:=3412) (c:=1065) (U:=5401144911269116626) (f:=12277028531817768) (δ:=5463161692584091644) (h:=655664060385) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_0_2 (hi : 13498≤Δ) (hl : Δ≤19117) (hg : ϵ≤reach 1) :
    covered 1 0 Δ ϵ := by
  exact box_sound (a:=123808) (w:=55270) (zCap:=15376) (P:=25934) (y:=19709) (m:=115017)
    (e:=3214) (c:=1078) (U:=4321309984073247894) (f:=10455393552803736) (δ:=4374349018505256004) (h:=558378256757) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_0_3 (hi : 19118≤Δ) (hl : Δ≤33805) (hg : ϵ≤reach 1) :
    covered 1 0 Δ ϵ := by
  exact box_sound (a:=154854) (w:=69477) (zCap:=19411) (P:=31993) (y:=24455) (m:=144394)
    (e:=4046) (c:=1352) (U:=10725335624306315475) (f:=25869366150944079) (δ:=10858017474092831964) (h:=1381573204473) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_0_4 (hi : 33806≤Δ) (hl : Δ≤53124) (hg : ϵ≤reach 1) :
    covered 1 0 Δ ϵ := by
  exact box_sound (a:=138004) (w:=62762) (zCap:=17914) (P:=29111) (y:=22742) (m:=129376)
    (e:=3640) (c:=1186) (U:=7029722854798071369) (f:=16550827664018466) (δ:=7115830419710214926) (h:=883909558473) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_0_5 (hi : 53125≤Δ) (hl : Δ≤62990) (hg : ϵ≤reach 1) :
    covered 1 0 Δ ϵ := by
  exact box_sound (a:=152229) (w:=69396) (zCap:=18991) (P:=32479) (y:=24732) (m:=142903)
    (e:=4016) (c:=1346) (U:=10472812984002991431) (f:=25304255212521725) (δ:=10605413598113713377) (h:=1351393024351) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_0_6 (hi : 62991≤Δ) (hl : Δ≤67627) (hg : ϵ≤reach 1) :
    covered 1 0 Δ ϵ := by
  exact box_sound (a:=150354) (w:=70414) (zCap:=22992) (P:=33097) (y:=24584) (m:=137729)
    (e:=3651) (c:=2669) (U:=10500155976145201562) (f:=51620412141071955) (δ:=10771572922591767935) (h:=2756827430630) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_0_7 (hi : 67628≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 1) :
    covered 1 0 Δ ϵ := by
  exact box_sound (a:=150897) (w:=69372) (zCap:=19911) (P:=32179) (y:=22205) (m:=141523)
    (e:=3953) (c:=1515) (U:=10339496195694160107) (f:=28364299551511258) (δ:=10489078858469913843) (h:=1514817023168) (by decide +kernel) hi hl hg

theorem band_1_0 (hδ : Δ≤71739) (hg : ϵ≤reach 1) : covered 1 0 Δ ϵ := by
  by_cases hx0 : Δ≤5660
  · exact corner_1_0_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤13497
  · exact corner_1_0_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤19117
  · exact corner_1_0_2 (by omega) hx2 hg
  by_cases hx3 : Δ≤33805
  · exact corner_1_0_3 (by omega) hx3 hg
  by_cases hx4 : Δ≤53124
  · exact corner_1_0_4 (by omega) hx4 hg
  by_cases hx5 : Δ≤62990
  · exact corner_1_0_5 (by omega) hx5 hg
  by_cases hx6 : Δ≤67627
  · exact corner_1_0_6 (by omega) hx6 hg
  exact corner_1_0_7 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_1_1_0 (hi : 0≤Δ) (hl : Δ≤20151) (hg : ϵ≤reach 1) :
    covered 1 1 Δ ϵ := by
  exact box_sound (a:=141884) (w:=63266) (zCap:=17726) (P:=29618) (y:=22745) (m:=131615)
    (e:=3651) (c:=1206) (U:=7429782702981643771) (f:=22347975224320282) (δ:=7532065712298611664) (h:=937758359786) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_1_1 (hi : 20152≤Δ) (hl : Δ≤46420) (hg : ϵ≤reach 1) :
    covered 1 1 Δ ϵ := by
  exact box_sound (a:=160149) (w:=71653) (zCap:=19726) (P:=33786) (y:=25515) (m:=149375)
    (e:=4141) (c:=1319) (U:=12270283670001069874) (f:=35403887681207978) (δ:=12435869207440546545) (h:=1485606248830) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_1_2 (hi : 46421≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 1) :
    covered 1 1 Δ ϵ := by
  exact box_sound (a:=105036) (w:=48188) (zCap:=14148) (P:=22358) (y:=16994) (m:=98658)
    (e:=2761) (c:=913) (U:=2417099880243335673) (f:=7299265896466902) (δ:=2451943862020484717) (h:=306289386220) (by decide +kernel) hi hl hg

theorem band_1_1 (hδ : Δ≤71739) (hg : ϵ≤reach 1) : covered 1 1 Δ ϵ := by
  by_cases hx0 : Δ≤20151
  · exact corner_1_1_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤46420
  · exact corner_1_1_1 (by omega) hx1 hg
  exact corner_1_1_2 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_1_2_0 (hi : 0≤Δ) (hl : Δ≤446) (hg : ϵ≤reach 1) :
    covered 1 2 Δ ϵ := by
  exact box_sound (a:=165717) (w:=73490) (zCap:=20533) (P:=34374) (y:=27942) (m:=152015)
    (e:=4138) (c:=1763) (U:=13490552196933738093) (f:=64299052097718173) (δ:=13747855838585790902) (h:=1962251345756) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_2_1 (hi : 447≤Δ) (hl : Δ≤1084) (hg : ϵ≤reach 1) :
    covered 1 2 Δ ϵ := by
  exact box_sound (a:=165529) (w:=73407) (zCap:=20235) (P:=34274) (y:=27674) (m:=151912)
    (e:=4136) (c:=1753) (U:=13423592027045571456) (f:=63663288840417533) (δ:=13678506495650315202) (h:=1942849390882) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_2_2 (hi : 1085≤Δ) (hl : Δ≤1851) (hg : ϵ≤reach 1) :
    covered 1 2 Δ ϵ := by
  exact box_sound (a:=161865) (w:=71832) (zCap:=19886) (P:=33553) (y:=27224) (m:=148552)
    (e:=4045) (c:=1721) (U:=12295765171989967747) (f:=58543632972680461) (δ:=12530351294134781427) (h:=1786609892966) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_2_3 (hi : 1852≤Δ) (hl : Δ≤3462) (hg : ϵ≤reach 1) :
    covered 1 2 Δ ϵ := by
  exact box_sound (a:=162203) (w:=71828) (zCap:=19703) (P:=33655) (y:=26989) (m:=148866)
    (e:=4049) (c:=1711) (U:=12347565508853667222) (f:=58321276249587615) (δ:=12581619052909047695) (h:=1779824104297) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_2_4 (hi : 3463≤Δ) (hl : Δ≤6147) (hg : ϵ≤reach 1) :
    covered 1 2 Δ ϵ := by
  exact box_sound (a:=161372) (w:=71730) (zCap:=19882) (P:=33425) (y:=26944) (m:=148260)
    (e:=4041) (c:=1705) (U:=12204632102232533537) (f:=57692676383699622) (δ:=12436753879469600748) (h:=1760640758780) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_2_5 (hi : 6148≤Δ) (hl : Δ≤10198) (hg : ϵ≤reach 1) :
    covered 1 2 Δ ϵ := by
  exact box_sound (a:=156875) (w:=69691) (zCap:=19680) (P:=32721) (y:=25951) (m:=144265)
    (e:=3931) (c:=1618) (U:=10933036885124688981) (f:=50403599026692081) (δ:=11136610558094868226) (h:=1538195771079) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_2_6 (hi : 10199≤Δ) (hl : Δ≤15987) (hg : ϵ≤reach 1) :
    covered 1 2 Δ ϵ := by
  exact box_sound (a:=160508) (w:=71455) (zCap:=19646) (P:=33414) (y:=26539) (m:=147720)
    (e:=4024) (c:=1699) (U:=12023769264121884787) (f:=56841104949876801) (δ:=12254598436179670195) (h:=1734652861020) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_2_7 (hi : 15988≤Δ) (hl : Δ≤23986) (hg : ϵ≤reach 1) :
    covered 1 2 Δ ϵ := by
  exact box_sound (a:=142109) (w:=63454) (zCap:=17396) (P:=29737) (y:=23476) (m:=131009)
    (e:=3571) (c:=1502) (U:=7455904021821918443) (f:=35137441487090107) (δ:=7599667767765920376) (h:=1072309615695) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_2_8 (hi : 23987≤Δ) (hl : Δ≤34796) (hg : ϵ≤reach 1) :
    covered 1 2 Δ ϵ := by
  exact box_sound (a:=162324) (w:=72553) (zCap:=20103) (P:=34013) (y:=26372) (m:=149904)
    (e:=4082) (c:=1734) (U:=12779837664520749813) (f:=60759253911180512) (δ:=13030937778787077344) (h:=1854225278052) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_2_9 (hi : 34797≤Δ) (hl : Δ≤49182) (hg : ϵ≤reach 1) :
    covered 1 2 Δ ϵ := by
  exact box_sound (a:=160851) (w:=72197) (zCap:=19848) (P:=33844) (y:=25904) (m:=148975)
    (e:=4059) (c:=1724) (U:=12487471140938678318) (f:=59394592871188924) (δ:=12736190983179384348) (h:=1812579128150) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_2_10 (hi : 49183≤Δ) (hl : Δ≤61137) (hg : ϵ≤reach 1) :
    covered 1 2 Δ ϵ := by
  exact box_sound (a:=161822) (w:=72828) (zCap:=20083) (P:=33969) (y:=25549) (m:=150246)
    (e:=4096) (c:=1737) (U:=12916860352619737131) (f:=61377884913216336) (δ:=13176684517115665835) (h:=1873104397987) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_2_11 (hi : 61138≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 1) :
    covered 1 2 Δ ϵ := by
  exact box_sound (a:=158313) (w:=72418) (zCap:=21982) (P:=33960) (y:=25690) (m:=147463)
    (e:=4040) (c:=1735) (U:=12355511308441414569) (f:=59789826822081769) (δ:=12611031028585938039) (h:=1824640711124) (by decide +kernel) hi hl hg

theorem band_1_2 (hδ : Δ≤71739) (hg : ϵ≤reach 1) : covered 1 2 Δ ϵ := by
  by_cases hx0 : Δ≤446
  · exact corner_1_2_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤1084
  · exact corner_1_2_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤1851
  · exact corner_1_2_2 (by omega) hx2 hg
  by_cases hx3 : Δ≤3462
  · exact corner_1_2_3 (by omega) hx3 hg
  by_cases hx4 : Δ≤6147
  · exact corner_1_2_4 (by omega) hx4 hg
  by_cases hx5 : Δ≤10198
  · exact corner_1_2_5 (by omega) hx5 hg
  by_cases hx6 : Δ≤15987
  · exact corner_1_2_6 (by omega) hx6 hg
  by_cases hx7 : Δ≤23986
  · exact corner_1_2_7 (by omega) hx7 hg
  by_cases hx8 : Δ≤34796
  · exact corner_1_2_8 (by omega) hx8 hg
  by_cases hx9 : Δ≤49182
  · exact corner_1_2_9 (by omega) hx9 hg
  by_cases hx10 : Δ≤61137
  · exact corner_1_2_10 (by omega) hx10 hg
  exact corner_1_2_11 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_1_3_0 (hi : 0≤Δ) (hl : Δ≤5660) (hg : ϵ≤reach 1) :
    covered 1 3 Δ ϵ := by
  exact box_sound (a:=164929) (w:=73335) (zCap:=20781) (P:=34275) (y:=27433) (m:=152011)
    (e:=4134) (c:=1132) (U:=13388118619261755529) (f:=61576385841062158) (δ:=13604963832670711747) (h:=1174476353475) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_3_1 (hi : 5661≤Δ) (hl : Δ≤13497) (hg : ϵ≤reach 1) :
    covered 1 3 Δ ϵ := by
  exact box_sound (a:=162137) (w:=72136) (zCap:=19914) (P:=33737) (y:=26812) (m:=149629)
    (e:=4068) (c:=1111) (U:=12529444653512755990) (f:=57454293971798010) (δ:=12733491295671188442) (h:=1095853690564) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_3_2 (hi : 13498≤Δ) (hl : Δ≤24101) (hg : ϵ≤reach 1) :
    covered 1 3 Δ ϵ := by
  exact box_sound (a:=155508) (w:=69533) (zCap:=19225) (P:=32581) (y:=25728) (m:=143852)
    (e:=3916) (c:=1067) (U:=10757546670003476659) (f:=49285397274604730) (δ:=10934575446183642006) (h:=940044351094) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_3_3 (hi : 24102≤Δ) (hl : Δ≤38225) (hg : ϵ≤reach 1) :
    covered 1 3 Δ ϵ := by
  exact box_sound (a:=156031) (w:=70132) (zCap:=19509) (P:=32757) (y:=25731) (m:=144763)
    (e:=3945) (c:=1082) (U:=11078571432922316713) (f:=51148330822384766) (δ:=11265047511071086906) (h:=975576988648) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_3_4 (hi : 38226≤Δ) (hl : Δ≤55987) (hg : ϵ≤reach 1) :
    covered 1 3 Δ ϵ := by
  exact box_sound (a:=153648) (w:=69256) (zCap:=19086) (P:=32270) (y:=24667) (m:=143044)
    (e:=3898) (c:=1065) (U:=10538083344588314161) (f:=48461701031829458) (δ:=10718048137096513732) (h:=924333592069) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_3_5 (hi : 55988≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 1) :
    covered 1 3 Δ ϵ := by
  exact box_sound (a:=160140) (w:=72508) (zCap:=20098) (P:=33788) (y:=25458) (m:=149566)
    (e:=4078) (c:=1114) (U:=12631229634995409313) (f:=58107462951932247) (δ:=12850506041171852979) (h:=1108311900176) (by decide +kernel) hi hl hg

theorem band_1_3 (hδ : Δ≤71739) (hg : ϵ≤reach 1) : covered 1 3 Δ ϵ := by
  by_cases hx0 : Δ≤5660
  · exact corner_1_3_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤13497
  · exact corner_1_3_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤24101
  · exact corner_1_3_2 (by omega) hx2 hg
  by_cases hx3 : Δ≤38225
  · exact corner_1_3_3 (by omega) hx3 hg
  by_cases hx4 : Δ≤55987
  · exact corner_1_3_4 (by omega) hx4 hg
  exact corner_1_3_5 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_1_4_0 (hi : 0≤Δ) (hl : Δ≤10680) (hg : ϵ≤reach 1) :
    covered 1 4 Δ ϵ := by
  exact box_sound (a:=158039) (w:=70219) (zCap:=19187) (P:=32936) (y:=26093) (m:=146054)
    (e:=3951) (c:=569) (U:=11282723245524966274) (f:=52896975259310888) (δ:=11443568034499912353) (h:=605357840645) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_4_1 (hi : 10681≤Δ) (hl : Δ≤24902) (hg : ϵ≤reach 1) :
    covered 1 4 Δ ϵ := by
  exact box_sound (a:=160094) (w:=71365) (zCap:=19580) (P:=33246) (y:=26032) (m:=148377)
    (e:=4016) (c:=582) (U:=12019072279051685542) (f:=56636707456067499) (δ:=12194361229349675700) (h:=648155679200) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_4_2 (hi : 24903≤Δ) (hl : Δ≤43628) (hg : ϵ≤reach 1) :
    covered 1 4 Δ ϵ := by
  exact box_sound (a:=151980) (w:=68346) (zCap:=18833) (P:=31795) (y:=24676) (m:=141434)
    (e:=3836) (c:=562) (U:=10008785891796913207) (f:=47665540729936117) (δ:=10159714285141969336) (h:=545488823662) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_1_4_3 (hi : 43629≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 1) :
    covered 1 4 Δ ϵ := by
  exact box_sound (a:=154860) (w:=70237) (zCap:=19765) (P:=32754) (y:=24439) (m:=144924)
    (e:=3934) (c:=581) (U:=11116357360084206935) (f:=53194328181216477) (δ:=11290496423513595508) (h:=608760774779) (by decide +kernel) hi hl hg

theorem band_1_4 (hδ : Δ≤71739) (hg : ϵ≤reach 1) : covered 1 4 Δ ϵ := by
  by_cases hx0 : Δ≤10680
  · exact corner_1_4_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤24902
  · exact corner_1_4_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤43628
  · exact corner_1_4_2 (by omega) hx2 hg
  exact corner_1_4_3 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_2_0_0 (hi : 0≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 2) :
    covered 2 0 Δ ϵ := by
  exact box_sound (a:=162033) (w:=72868) (zCap:=20244) (P:=34061) (y:=25278) (m:=151459)
    (e:=4250) (c:=1154) (U:=13060296951551412752) (f:=15424666734308345) (δ:=13284682946091115768) (h:=1294489548320) (by decide +kernel) hi hl hg

theorem band_2_0 (hδ : Δ≤71739) (hg : ϵ≤reach 2) : covered 2 0 Δ ϵ := by
  exact corner_2_0_0 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_2_1_0 (hi : 0≤Δ) (hl : Δ≤38021) (hg : ϵ≤reach 2) :
    covered 2 1 Δ ϵ := by
  exact box_sound (a:=159006) (w:=70993) (zCap:=19648) (P:=33148) (y:=25565) (m:=147560)
    (e:=4105) (c:=977) (U:=11777371025053291486) (f:=17571209849611034) (δ:=11975749866284630806) (h:=1005432692506) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_1_1 (hi : 38022≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 2) :
    covered 2 1 Δ ϵ := by
  exact box_sound (a:=158913) (w:=72073) (zCap:=20175) (P:=33635) (y:=25444) (m:=148632)
    (e:=4152) (c:=983) (U:=12302264602446810771) (f:=18339955561670796) (δ:=12514040493115298192) (h:=1049420674992) (by decide +kernel) hi hl hg

theorem band_2_1 (hδ : Δ≤71739) (hg : ϵ≤reach 2) : covered 2 1 Δ ϵ := by
  by_cases hx0 : Δ≤38021
  · exact corner_2_1_0 (by omega) hx0 hg
  exact corner_2_1_1 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_2_2_0 (hi : 0≤Δ) (hl : Δ≤446) (hg : ϵ≤reach 2) :
    covered 2 2 Δ ϵ := by
  exact box_sound (a:=165373) (w:=73318) (zCap:=20253) (P:=34271) (y:=27273) (m:=151700)
    (e:=4129) (c:=880) (U:=13360683397403017722) (f:=31857081139898902) (δ:=13615646502527605024) (h:=972200962522) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_2_1 (hi : 447≤Δ) (hl : Δ≤1084) (hg : ϵ≤reach 2) :
    covered 2 2 Δ ϵ := by
  exact box_sound (a:=164750) (w:=73018) (zCap:=19894) (P:=34112) (y:=27477) (m:=151182)
    (e:=4116) (c:=867) (U:=13142302210057291194) (f:=30976795309309493) (δ:=13390370868123143001) (h:=945336770914) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_2_2 (hi : 1085≤Δ) (hl : Δ≤2531) (hg : ϵ≤reach 2) :
    covered 2 2 Δ ϵ := by
  exact box_sound (a:=163749) (w:=72744) (zCap:=20002) (P:=33908) (y:=27579) (m:=150303)
    (e:=4095) (c:=873) (U:=12895587810605639208) (f:=30785116425232936) (δ:=13142461323556123780) (h:=939487195595) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_2_3 (hi : 2532≤Δ) (hl : Δ≤3843) (hg : ϵ≤reach 2) :
    covered 2 2 Δ ϵ := by
  exact box_sound (a:=163448) (w:=72335) (zCap:=19910) (P:=33843) (y:=27123) (m:=150021)
    (e:=4080) (c:=860) (U:=12719280587300103470) (f:=29963179026513208) (δ:=12959862704018180495) (h:=914403656815) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_2_4 (hi : 3844≤Δ) (hl : Δ≤6147) (hg : ϵ≤reach 2) :
    covered 2 2 Δ ϵ := by
  exact box_sound (a:=161478) (w:=71714) (zCap:=19748) (P:=33567) (y:=26885) (m:=148313)
    (e:=4038) (c:=857) (U:=12214663309354689470) (f:=29008916844665321) (δ:=12448093330486748065) (h:=885281886129) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_2_5 (hi : 6148≤Δ) (hl : Δ≤9713) (hg : ϵ≤reach 2) :
    covered 2 2 Δ ϵ := by
  exact box_sound (a:=154543) (w:=68622) (zCap:=18653) (P:=31969) (y:=25701) (m:=142018)
    (e:=3866) (c:=823) (U:=10238427218176431481) (f:=24383801678335484) (δ:=10435303088110136272) (h:=744134572704) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_2_6 (hi : 9714≤Δ) (hl : Δ≤14885) (hg : ϵ≤reach 2) :
    covered 2 2 Δ ϵ := by
  exact box_sound (a:=159157) (w:=70698) (zCap:=19603) (P:=32947) (y:=26041) (m:=146409)
    (e:=3985) (c:=845) (U:=11569869076994932000) (f:=27443919380463137) (δ:=11792535385565119870) (h:=837521953750) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_2_7 (hi : 14886≤Δ) (hl : Δ≤22099) (hg : ϵ≤reach 2) :
    covered 2 2 Δ ϵ := by
  exact box_sound (a:=160303) (w:=71600) (zCap:=19791) (P:=33465) (y:=26106) (m:=147708)
    (e:=4026) (c:=859) (U:=12073513215655197268) (f:=28864750093006008) (δ:=12309296108933917846) (h:=880882266022) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_2_8 (hi : 22100≤Δ) (hl : Δ≤31911) (hg : ϵ≤reach 2) :
    covered 2 2 Δ ϵ := by
  exact box_sound (a:=157480) (w:=70484) (zCap:=19614) (P:=32877) (y:=25799) (m:=145390)
    (e:=3964) (c:=844) (U:=11336719296663984959) (f:=27050987711566503) (δ:=11559711424285488130) (h:=825530630847) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_2_9 (hi : 31912≤Δ) (hl : Δ≤45027) (hg : ϵ≤reach 2) :
    covered 2 2 Δ ϵ := by
  exact box_sound (a:=162545) (w:=72865) (zCap:=19994) (P:=34054) (y:=26275) (m:=150428)
    (e:=4099) (c:=870) (U:=12961486601969496823) (f:=30810387566055593) (δ:=13218552075833484298) (h:=940258409609) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_2_10 (hi : 45028≤Δ) (hl : Δ≤59184) (hg : ϵ≤reach 2) :
    covered 2 2 Δ ϵ := by
  exact box_sound (a:=160820) (w:=72372) (zCap:=19914) (P:=33795) (y:=25347) (m:=149256)
    (e:=4069) (c:=864) (U:=12587975315567332527) (f:=29951637389606508) (δ:=12841110891598913555) (h:=914051434009) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_2_11 (hi : 59185≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 2) :
    covered 2 2 Δ ϵ := by
  exact box_sound (a:=156222) (w:=70463) (zCap:=19575) (P:=32828) (y:=24627) (m:=145349)
    (e:=3963) (c:=840) (U:=11320235745796803727) (f:=26886260941888180) (δ:=11550039718705006252) (h:=820503568784) (by decide +kernel) hi hl hg

theorem band_2_2 (hδ : Δ≤71739) (hg : ϵ≤reach 2) : covered 2 2 Δ ϵ := by
  by_cases hx0 : Δ≤446
  · exact corner_2_2_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤1084
  · exact corner_2_2_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤2531
  · exact corner_2_2_2 (by omega) hx2 hg
  by_cases hx3 : Δ≤3843
  · exact corner_2_2_3 (by omega) hx3 hg
  by_cases hx4 : Δ≤6147
  · exact corner_2_2_4 (by omega) hx4 hg
  by_cases hx5 : Δ≤9713
  · exact corner_2_2_5 (by omega) hx5 hg
  by_cases hx6 : Δ≤14885
  · exact corner_2_2_6 (by omega) hx6 hg
  by_cases hx7 : Δ≤22099
  · exact corner_2_2_7 (by omega) hx7 hg
  by_cases hx8 : Δ≤31911
  · exact corner_2_2_8 (by omega) hx8 hg
  by_cases hx9 : Δ≤45027
  · exact corner_2_2_9 (by omega) hx9 hg
  by_cases hx10 : Δ≤59184
  · exact corner_2_2_10 (by omega) hx10 hg
  exact corner_2_2_11 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_2_3_0 (hi : 0≤Δ) (hl : Δ≤5660) (hg : ϵ≤reach 2) :
    covered 2 3 Δ ϵ := by
  exact box_sound (a:=154475) (w:=68613) (zCap:=18799) (P:=31976) (y:=25671) (m:=142367)
    (e:=3872) (c:=527) (U:=10249341999425455309) (f:=23431699475113594) (δ:=10414374480751348255) (h:=446924199584) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_3_1 (hi : 5661≤Δ) (hl : Δ≤13497) (hg : ϵ≤reach 2) :
    covered 2 3 Δ ϵ := by
  exact box_sound (a:=158664) (w:=70650) (zCap:=19553) (P:=33027) (y:=26148) (m:=146439)
    (e:=3983) (c:=544) (U:=11511255745373625956) (f:=26411878263671617) (δ:=11698857217787327536) (h:=503766598963) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_3_2 (hi : 13498≤Δ) (hl : Δ≤24101) (hg : ϵ≤reach 2) :
    covered 2 3 Δ ϵ := by
  exact box_sound (a:=160247) (w:=71634) (zCap:=20142) (P:=33420) (y:=26591) (m:=148228)
    (e:=4035) (c:=553) (U:=12131712584603326872) (f:=27953458181331991) (δ:=12332525270124459075) (h:=533169902446) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_3_3 (hi : 24102≤Δ) (hl : Δ≤38225) (hg : ϵ≤reach 2) :
    covered 2 3 Δ ϵ := by
  exact box_sound (a:=159843) (w:=71822) (zCap:=19966) (P:=33516) (y:=26274) (m:=148307)
    (e:=4042) (c:=552) (U:=12192281713570914297) (f:=28031457061925660) (δ:=12396675330866276508) (h:=534657613029) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_3_4 (hi : 38226≤Δ) (hl : Δ≤55987) (hg : ϵ≤reach 2) :
    covered 2 3 Δ ϵ := by
  exact box_sound (a:=157724) (w:=71137) (zCap:=19699) (P:=33282) (y:=25412) (m:=146835)
    (e:=4001) (c:=547) (U:=11726208971898191058) (f:=26983274256227344) (δ:=11926616272893439622) (h:=514665112615) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_3_5 (hi : 55988≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 2) :
    covered 2 3 Δ ϵ := by
  exact box_sound (a:=161487) (w:=73091) (zCap:=20240) (P:=34112) (y:=25505) (m:=150815)
    (e:=4111) (c:=561) (U:=13053662641186438661) (f:=29991930479415044) (δ:=13280019890177333898) (h:=572050675954) (by decide +kernel) hi hl hg

theorem band_2_3 (hδ : Δ≤71739) (hg : ϵ≤reach 2) : covered 2 3 Δ ϵ := by
  by_cases hx0 : Δ≤5660
  · exact corner_2_3_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤13497
  · exact corner_2_3_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤24101
  · exact corner_2_3_2 (by omega) hx2 hg
  by_cases hx3 : Δ≤38225
  · exact corner_2_3_3 (by omega) hx3 hg
  by_cases hx4 : Δ≤55987
  · exact corner_2_3_4 (by omega) hx4 hg
  exact corner_2_3_5 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_2_4_0 (hi : 0≤Δ) (hl : Δ≤10680) (hg : ϵ≤reach 2) :
    covered 2 4 Δ ϵ := by
  exact box_sound (a:=163986) (w:=72859) (zCap:=20045) (P:=34096) (y:=26917) (m:=151576)
    (e:=4102) (c:=294) (U:=13084879536193185417) (f:=30547009551487496) (δ:=13270649224574746636) (h:=349582781428) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_4_1 (hi : 10681≤Δ) (hl : Δ≤24902) (hg : ϵ≤reach 2) :
    covered 2 4 Δ ϵ := by
  exact box_sound (a:=142333) (w:=63327) (zCap:=17999) (P:=29553) (y:=23028) (m:=131895)
    (e:=3567) (c:=257) (U:=7502564882426859755) (f:=17551264544220429) (δ:=7611206181561177323) (h:=200858282596) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_4_2 (hi : 24903≤Δ) (hl : Δ≤43628) (hg : ϵ≤reach 2) :
    covered 2 4 Δ ϵ := by
  exact box_sound (a:=156713) (w:=70560) (zCap:=19966) (P:=32887) (y:=25374) (m:=145846)
    (e:=3957) (c:=290) (U:=11367501482149235595) (f:=27102332439039390) (δ:=11539135389088584975) (h:=310161580342) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_2_4_3 (hi : 43629≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 2) :
    covered 2 4 Δ ϵ := by
  exact box_sound (a:=146328) (w:=66384) (zCap:=18944) (P:=30928) (y:=23169) (m:=136936)
    (e:=3717) (c:=275) (U:=8873118335695433461) (f:=21282337092227192) (δ:=9012459742027458213) (h:=243557019336) (by decide +kernel) hi hl hg

theorem band_2_4 (hδ : Δ≤71739) (hg : ϵ≤reach 2) : covered 2 4 Δ ϵ := by
  by_cases hx0 : Δ≤10680
  · exact corner_2_4_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤24902
  · exact corner_2_4_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤43628
  · exact corner_2_4_2 (by omega) hx2 hg
  exact corner_2_4_3 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_3_0_0 (hi : 0≤Δ) (hl : Δ≤38021) (hg : ϵ≤reach 3) :
    covered 3 0 Δ ϵ := by
  exact box_sound (a:=156964) (w:=70281) (zCap:=19478) (P:=32897) (y:=25445) (m:=145535)
    (e:=4138) (c:=1005) (U:=11216940839039393920) (f:=8267403874885366) (δ:=11443756318796994472) (h:=946129288661) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_0_1 (hi : 38022≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 3) :
    covered 3 0 Δ ϵ := by
  exact box_sound (a:=159044) (w:=72385) (zCap:=20073) (P:=33802) (y:=25489) (m:=148071)
    (e:=4205) (c:=1146) (U:=12363280813738647724) (f:=9910649984608924) (δ:=12639002843542503994) (h:=1134183881906) (by decide +kernel) hi hl hg

theorem band_3_0 (hδ : Δ≤71739) (hg : ϵ≤reach 3) : covered 3 0 Δ ϵ := by
  by_cases hx0 : Δ≤38021
  · exact corner_3_0_0 (by omega) hx0 hg
  exact corner_3_0_1 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_3_1_0 (hi : 0≤Δ) (hl : Δ≤38021) (hg : ϵ≤reach 3) :
    covered 3 1 Δ ϵ := by
  exact box_sound (a:=158892) (w:=70911) (zCap:=19695) (P:=33165) (y:=25640) (m:=147733)
    (e:=4164) (c:=743) (U:=11732419509465421600) (f:=10341216334661762) (δ:=11938571316260916233) (h:=749523583827) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_1_1 (hi : 38022≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 3) :
    covered 3 1 Δ ϵ := by
  exact box_sound (a:=159642) (w:=72248) (zCap:=19985) (P:=33805) (y:=25282) (m:=148776)
    (e:=4168) (c:=891) (U:=12433155964949849395) (f:=12322973831335557) (δ:=12683569131293122076) (h:=893159876997) (by decide +kernel) hi hl hg

theorem band_3_1 (hδ : Δ≤71739) (hg : ϵ≤reach 3) : covered 3 1 Δ ϵ := by
  by_cases hx0 : Δ≤38021
  · exact corner_3_1_0 (by omega) hx0 hg
  exact corner_3_1_1 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_0 (hi : 0≤Δ) (hl : Δ≤2999) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=159626) (w:=70831) (zCap:=19863) (P:=33237) (y:=26773) (m:=140042)
    (e:=3700) (c:=2502) (U:=11055403359151493694) (f:=54076975529367792) (δ:=11868407770227584309) (h:=2681734778907) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_1 (hi : 3000≤Δ) (hl : Δ≤7451) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=150107) (w:=66763) (zCap:=18673) (P:=31178) (y:=25015) (m:=131875)
    (e:=3490) (c:=2345) (U:=8696064528589496930) (f:=42343405571253270) (δ:=9334821385483518327) (h:=2099854554849) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_2 (hi : 7452≤Δ) (hl : Δ≤10789) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=160966) (w:=71576) (zCap:=20202) (P:=33434) (y:=26821) (m:=141438)
    (e:=3740) (c:=2525) (U:=11510357758067636159) (f:=56258963620400214) (δ:=12361182085521958163) (h:=2789941890966) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_3 (hi : 10790≤Δ) (hl : Δ≤15671) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=165960) (w:=73388) (zCap:=20392) (P:=34482) (y:=27145) (m:=146086)
    (e:=3856) (c:=2535) (U:=12901385242056203505) (f:=61270320681877258) (δ:=13831421281977190131) (h:=3038460421999) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_4 (hi : 15672≤Δ) (hl : Δ≤19299) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=160091) (w:=71506) (zCap:=20264) (P:=33570) (y:=26686) (m:=140930)
    (e:=3731) (c:=2513) (U:=11409410204337281804) (f:=55716434564387508) (δ:=12257455851979949176) (h:=2763037297581) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_5 (hi : 19300≤Δ) (hl : Δ≤24550) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=158380) (w:=70842) (zCap:=19810) (P:=33135) (y:=26384) (m:=140388)
    (e:=3744) (c:=2284) (U:=11033941244307931111) (f:=49134759802781779) (δ:=11784761549646932556) (h:=2436645040269) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_6 (hi : 24551≤Δ) (hl : Δ≤28427) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=163444) (w:=73290) (zCap:=20367) (P:=34241) (y:=27052) (m:=144138)
    (e:=3821) (c:=2580) (U:=12507652257669132951) (f:=61318134625871076) (δ:=13447365348739137778) (h:=3040831566377) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_7 (hi : 28428≤Δ) (hl : Δ≤33994) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=161215) (w:=72296) (zCap:=20080) (P:=33775) (y:=26549) (m:=143513)
    (e:=3840) (c:=2241) (U:=11971180181660837650) (f:=51157579535502379) (δ:=12758439876695339959) (h:=2536958824011) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_8 (hi : 33995≤Δ) (hl : Δ≤38084) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=162857) (w:=73390) (zCap:=22098) (P:=34506) (y:=26814) (m:=139008)
    (e:=3433) (c:=3427) (U:=12336544669779522486) (f:=76168694289393548) (δ:=13512263486674453683) (h:=3777286627816) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_9 (hi : 38085≤Δ) (hl : Δ≤43922) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=161571) (w:=73012) (zCap:=21735) (P:=34259) (y:=26712) (m:=139774)
    (e:=3510) (c:=2976) (U:=12190873957274810820) (f:=64127390982893190) (δ:=13185010949560789913) (h:=3180145579444) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_10 (hi : 43923≤Δ) (hl : Δ≤51984) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=142217) (w:=64280) (zCap:=19098) (P:=30182) (y:=23312) (m:=123179)
    (e:=3091) (c:=2621) (U:=7340590092808547214) (f:=38580260787799818) (δ:=7942241359600502230) (h:=1913236199347) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_11 (hi : 51985≤Δ) (hl : Δ≤62454) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=155026) (w:=70446) (zCap:=20980) (P:=33002) (y:=25425) (m:=134570)
    (e:=3384) (c:=2865) (U:=10512562028600812493) (f:=55294151907688185) (δ:=11381488330291891506) (h:=2742095851136) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_2_12 (hi : 62455≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 3) :
    covered 3 2 Δ ϵ := by
  exact box_sound (a:=145356) (w:=66420) (zCap:=19826) (P:=31113) (y:=23733) (m:=126337)
    (e:=3180) (c:=2714) (U:=8238187887203357913) (f:=43733547547280263) (δ:=8930090800180844169) (h:=2168793175181) (by decide +kernel) hi hl hg

theorem band_3_2 (hδ : Δ≤71739) (hg : ϵ≤reach 3) : covered 3 2 Δ ϵ := by
  by_cases hx0 : Δ≤2999
  · exact corner_3_2_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤7451
  · exact corner_3_2_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤10789
  · exact corner_3_2_2 (by omega) hx2 hg
  by_cases hx3 : Δ≤15671
  · exact corner_3_2_3 (by omega) hx3 hg
  by_cases hx4 : Δ≤19299
  · exact corner_3_2_4 (by omega) hx4 hg
  by_cases hx5 : Δ≤24550
  · exact corner_3_2_5 (by omega) hx5 hg
  by_cases hx6 : Δ≤28427
  · exact corner_3_2_6 (by omega) hx6 hg
  by_cases hx7 : Δ≤33994
  · exact corner_3_2_7 (by omega) hx7 hg
  by_cases hx8 : Δ≤38084
  · exact corner_3_2_8 (by omega) hx8 hg
  by_cases hx9 : Δ≤43922
  · exact corner_3_2_9 (by omega) hx9 hg
  by_cases hx10 : Δ≤51984
  · exact corner_3_2_10 (by omega) hx10 hg
  by_cases hx11 : Δ≤62454
  · exact corner_3_2_11 (by omega) hx11 hg
  exact corner_3_2_12 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_3_3_0 (hi : 0≤Δ) (hl : Δ≤5660) (hg : ϵ≤reach 3) :
    covered 3 3 Δ ϵ := by
  exact box_sound (a:=162058) (w:=71856) (zCap:=20050) (P:=33639) (y:=26718) (m:=149290)
    (e:=4139) (c:=662) (U:=12334129174955675951) (f:=19168268995391225) (δ:=12594140429136220503) (h:=731211433235) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_3_1 (hi : 5661≤Δ) (hl : Δ≤13497) (hg : ϵ≤reach 3) :
    covered 3 3 Δ ϵ := by
  exact box_sound (a:=162595) (w:=72384) (zCap:=20189) (P:=33863) (y:=27076) (m:=150071)
    (e:=4166) (c:=664) (U:=12638029343639822918) (f:=19599096002668343) (δ:=12905642415175769148) (h:=747646179302) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_3_2 (hi : 13498≤Δ) (hl : Δ≤24101) (hg : ϵ≤reach 3) :
    covered 3 3 Δ ϵ := by
  exact box_sound (a:=147460) (w:=65801) (zCap:=18212) (P:=30753) (y:=24264) (m:=136392)
    (e:=3787) (c:=603) (U:=8619820693226149029) (f:=13360518353098375) (δ:=8803871333664518452) (h:=509663328289) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_3_3 (hi : 24102≤Δ) (hl : Δ≤31587) (hg : ϵ≤reach 3) :
    covered 3 3 Δ ϵ := by
  exact box_sound (a:=160841) (w:=72117) (zCap:=20036) (P:=33673) (y:=26448) (m:=149049)
    (e:=4145) (c:=660) (U:=12358607098142409342) (f:=19182230354390866) (δ:=12624499311695579711) (h:=731744016815) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_3_4 (hi : 31588≤Δ) (hl : Δ≤41745) (hg : ϵ≤reach 3) :
    covered 3 3 Δ ϵ := by
  exact box_sound (a:=162245) (w:=72926) (zCap:=20323) (P:=34028) (y:=26454) (m:=148780)
    (e:=4032) (c:=955) (U:=12834442182813421429) (f:=25507260779997813) (δ:=13190973252002685904) (h:=973024779511) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_3_5 (hi : 41746≤Δ) (hl : Δ≤55302) (hg : ϵ≤reach 3) :
    covered 3 3 Δ ϵ := by
  exact box_sound (a:=162311) (w:=73290) (zCap:=20411) (P:=34189) (y:=26290) (m:=149277)
    (e:=4050) (c:=955) (U:=13041651458800358879) (f:=25839517015522269) (δ:=13406835620741880559) (h:=985699349042) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_3_6 (hi : 55303≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 3) :
    covered 3 3 Δ ϵ := by
  exact box_sound (a:=161062) (w:=73223) (zCap:=20421) (P:=34184) (y:=25863) (m:=148663)
    (e:=4040) (c:=950) (U:=12904533342516527712) (f:=25537211794510720) (δ:=13270248808302407638) (h:=974167320043) (by decide +kernel) hi hl hg

theorem band_3_3 (hδ : Δ≤71739) (hg : ϵ≤reach 3) : covered 3 3 Δ ϵ := by
  by_cases hx0 : Δ≤5660
  · exact corner_3_3_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤13497
  · exact corner_3_3_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤24101
  · exact corner_3_3_2 (by omega) hx2 hg
  by_cases hx3 : Δ≤31587
  · exact corner_3_3_3 (by omega) hx3 hg
  by_cases hx4 : Δ≤41745
  · exact corner_3_3_4 (by omega) hx4 hg
  by_cases hx5 : Δ≤55302
  · exact corner_3_3_5 (by omega) hx5 hg
  exact corner_3_3_6 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_3_4_0 (hi : 0≤Δ) (hl : Δ≤10680) (hg : ϵ≤reach 3) :
    covered 3 4 Δ ϵ := by
  exact box_sound (a:=161671) (w:=71853) (zCap:=19552) (P:=33696) (y:=26438) (m:=149432)
    (e:=4044) (c:=193) (U:=12360464123073550330) (f:=19218604954582046) (δ:=12535779201666923549) (h:=219939479309) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_4_1 (hi : 10681≤Δ) (hl : Δ≤24902) (hg : ϵ≤reach 3) :
    covered 3 4 Δ ϵ := by
  exact box_sound (a:=150840) (w:=67240) (zCap:=18708) (P:=31476) (y:=24618) (m:=139792)
    (e:=3783) (c:=182) (U:=9487813228111637550) (f:=14836294341816325) (δ:=9625566917104219742) (h:=169787914374) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_4_2 (hi : 24903≤Δ) (hl : Δ≤43628) (hg : ϵ≤reach 3) :
    covered 3 4 Δ ϵ := by
  exact box_sound (a:=153674) (w:=69054) (zCap:=19304) (P:=32288) (y:=24977) (m:=142979)
    (e:=3875) (c:=189) (U:=10463483053809028346) (f:=16577227254407569) (δ:=10620953685882583571) (h:=189711310438) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_3_4_3 (hi : 43629≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 3) :
    covered 3 4 Δ ϵ := by
  exact box_sound (a:=158407) (w:=71743) (zCap:=20177) (P:=33383) (y:=25262) (m:=148236)
    (e:=4023) (c:=197) (U:=12131131475506687491) (f:=19247598544829598) (δ:=12320160582469544074) (h:=220271284617) (by decide +kernel) hi hl hg

theorem band_3_4 (hδ : Δ≤71739) (hg : ϵ≤reach 3) : covered 3 4 Δ ϵ := by
  by_cases hx0 : Δ≤10680
  · exact corner_3_4_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤24902
  · exact corner_3_4_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤43628
  · exact corner_3_4_2 (by omega) hx2 hg
  exact corner_3_4_3 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_4_0_0 (hi : 0≤Δ) (hl : Δ≤38021) (hg : ϵ≤reach 4) :
    covered 4 0 Δ ϵ := by
  exact box_sound (a:=141395) (w:=63425) (zCap:=17524) (P:=29879) (y:=22484) (m:=129827)
    (e:=3693) (c:=1020) (U:=7321107550740153389) (f:=5482355758737358) (δ:=7565509976653836962) (h:=794714045838) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_0_1 (hi : 38022≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 4) :
    covered 4 0 Δ ϵ := by
  exact box_sound (a:=154035) (w:=70142) (zCap:=19972) (P:=32859) (y:=24252) (m:=142184)
    (e:=4049) (c:=1185) (U:=10772643410074496550) (f:=8515577054782874) (δ:=11156647520572190678) (h:=1234405243232) (by decide +kernel) hi hl hg

theorem band_4_0 (hδ : Δ≤71739) (hg : ϵ≤reach 4) : covered 4 0 Δ ϵ := by
  by_cases hx0 : Δ≤38021
  · exact corner_4_0_0 (by omega) hx0 hg
  exact corner_4_0_1 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_4_1_0 (hi : 0≤Δ) (hl : Δ≤38021) (hg : ϵ≤reach 4) :
    covered 4 1 Δ ϵ := by
  exact box_sound (a:=132231) (w:=59255) (zCap:=16708) (P:=27592) (y:=21176) (m:=122364)
    (e:=3448) (c:=616) (U:=5641048177535225092) (f:=4465762065543073) (δ:=5777611016017763720) (h:=391817197829) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_1_1 (hi : 38022≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 4) :
    covered 4 1 Δ ϵ := by
  exact box_sound (a:=149073) (w:=67381) (zCap:=18748) (P:=31521) (y:=23498) (m:=138910)
    (e:=3916) (c:=695) (U:=9395022427126557384) (f:=7347487284165479) (δ:=9623488292873956520) (h:=644654111999) (by decide +kernel) hi hl hg

theorem band_4_1 (hδ : Δ≤71739) (hg : ϵ≤reach 4) : covered 4 1 Δ ϵ := by
  by_cases hx0 : Δ≤38021
  · exact corner_4_1_0 (by omega) hx0 hg
  exact corner_4_1_1 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_4_2_0 (hi : 0≤Δ) (hl : Δ≤10680) (hg : ϵ≤reach 4) :
    covered 4 2 Δ ϵ := by
  exact box_sound (a:=130436) (w:=57629) (zCap:=17650) (P:=26972) (y:=21171) (m:=108702)
    (e:=2692) (c:=2671) (U:=4666279730747226601) (f:=27783026795644578) (δ:=5282029286451400176) (h:=1589757545222) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_2_1 (hi : 10681≤Δ) (hl : Δ≤18218) (hg : ϵ≤reach 4) :
    covered 4 2 Δ ϵ := by
  exact box_sound (a:=112617) (w:=50153) (zCap:=14347) (P:=23626) (y:=18402) (m:=93929)
    (e:=2333) (c:=2332) (U:=2630804100079901092) (f:=15827857788030444) (δ:=2983414215782212192) (h:=905677287371) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_2_2 (hi : 18219≤Δ) (hl : Δ≤28442) (hg : ϵ≤reach 4) :
    covered 4 2 Δ ϵ := by
  exact box_sound (a:=153199) (w:=68288) (zCap:=19696) (P:=31937) (y:=24316) (m:=128031)
    (e:=3183) (c:=3168) (U:=9055222658795813952) (f:=54261755166072653) (δ:=10272521249883595235) (h:=3104882535901) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_2_3 (hi : 28443≤Δ) (hl : Δ≤42083) (hg : ϵ≤reach 4) :
    covered 4 2 Δ ϵ := by
  exact box_sound (a:=159390) (w:=71842) (zCap:=21298) (P:=34086) (y:=25934) (m:=133535)
    (e:=3330) (c:=3322) (U:=10927772217534698457) (f:=65770723836819231) (δ:=12416950827083617088) (h:=3763431005678) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_2_4 (hi : 42084≤Δ) (hl : Δ≤57801) (hg : ϵ≤reach 4) :
    covered 4 2 Δ ϵ := by
  exact box_sound (a:=153156) (w:=68609) (zCap:=19879) (P:=32192) (y:=23883) (m:=128539)
    (e:=3195) (c:=3193) (U:=9225433122371634483) (f:=55303395274835643) (δ:=10490874652111450511) (h:=3164485661021) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_2_5 (hi : 57802≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 4) :
    covered 4 2 Δ ϵ := by
  exact box_sound (a:=88599) (w:=39795) (zCap:=11292) (P:=18694) (y:=13964) (m:=74556)
    (e:=1855) (c:=1847) (U:=1042641484078916610) (f:=6218520362523264) (δ:=1186254993281281883) (h:=355826589348) (by decide +kernel) hi hl hg

theorem band_4_2 (hδ : Δ≤71739) (hg : ϵ≤reach 4) : covered 4 2 Δ ϵ := by
  by_cases hx0 : Δ≤10680
  · exact corner_4_2_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤18218
  · exact corner_4_2_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤28442
  · exact corner_4_2_2 (by omega) hx2 hg
  by_cases hx3 : Δ≤42083
  · exact corner_4_2_3 (by omega) hx3 hg
  by_cases hx4 : Δ≤57801
  · exact corner_4_2_4 (by omega) hx4 hg
  exact corner_4_2_5 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_4_3_0 (hi : 0≤Δ) (hl : Δ≤10680) (hg : ϵ≤reach 4) :
    covered 4 3 Δ ϵ := by
  exact box_sound (a:=149916) (w:=66587) (zCap:=18390) (P:=31126) (y:=24699) (m:=137399)
    (e:=3784) (c:=619) (U:=9015699812194947532) (f:=12278808686204120) (δ:=9263275114469472406) (h:=562079255045) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_3_1 (hi : 10681≤Δ) (hl : Δ≤24902) (hg : ϵ≤reach 4) :
    covered 4 3 Δ ϵ := by
  exact box_sound (a:=155163) (w:=69400) (zCap:=19066) (P:=32278) (y:=25542) (m:=142702)
    (e:=3940) (c:=643) (U:=10541592430257310842) (f:=14327643480082261) (δ:=10833587250870708498) (h:=655867468876) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_3_2 (hi : 24903≤Δ) (hl : Δ≤43628) (hg : ϵ≤reach 4) :
    covered 4 3 Δ ϵ := by
  exact box_sound (a:=155376) (w:=69949) (zCap:=19488) (P:=32523) (y:=25466) (m:=143484)
    (e:=3968) (c:=644) (U:=10830816292670194664) (f:=14619028620540990) (δ:=11132926674504396375) (h:=669206022059) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_3_3 (hi : 43629≤Δ) (hl : Δ≤58527) (hg : ϵ≤reach 4) :
    covered 4 3 Δ ϵ := by
  exact box_sound (a:=160395) (w:=72799) (zCap:=20111) (P:=34014) (y:=26012) (m:=148635)
    (e:=4119) (c:=667) (U:=12577782753522898670) (f:=16951415228571030) (δ:=12931946952334588603) (h:=775974207851) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_3_4 (hi : 58528≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 4) :
    covered 4 3 Δ ϵ := by
  exact box_sound (a:=137406) (w:=62248) (zCap:=18413) (P:=29352) (y:=21814) (m:=124164)
    (e:=3239) (c:=949) (U:=6688709251347136418) (f:=15204776403529952) (δ:=7009446371926414657) (h:=696019427652) (by decide +kernel) hi hl hg

theorem band_4_3 (hδ : Δ≤71739) (hg : ϵ≤reach 4) : covered 4 3 Δ ϵ := by
  by_cases hx0 : Δ≤10680
  · exact corner_4_3_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤24902
  · exact corner_4_3_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤43628
  · exact corner_4_3_2 (by omega) hx2 hg
  by_cases hx3 : Δ≤58527
  · exact corner_4_3_3 (by omega) hx3 hg
  exact corner_4_3_4 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_4_4_0 (hi : 0≤Δ) (hl : Δ≤10680) (hg : ϵ≤reach 4) :
    covered 4 4 Δ ϵ := by
  exact box_sound (a:=161524) (w:=71994) (zCap:=19873) (P:=33431) (y:=27057) (m:=149368)
    (e:=4050) (c:=146) (U:=12386369990756985323) (f:=14569107370535869) (δ:=12563572183440371011) (h:=166730202147) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_4_1 (hi : 10681≤Δ) (hl : Δ≤24902) (hg : ϵ≤reach 4) :
    covered 4 4 Δ ϵ := by
  exact box_sound (a:=151942) (w:=67875) (zCap:=18739) (P:=31688) (y:=24800) (m:=140854)
    (e:=3816) (c:=138) (U:=9801429890939922470) (f:=11535155337318939) (δ:=9944233762239914843) (h:=132009376572) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_4_2 (hi : 24903≤Δ) (hl : Δ≤43628) (hg : ϵ≤reach 4) :
    covered 4 4 Δ ϵ := by
  exact box_sound (a:=148731) (w:=66983) (zCap:=18520) (P:=31198) (y:=24362) (m:=138424)
    (e:=3756) (c:=138) (U:=9210686832296652976) (f:=11002999042927605) (δ:=9350046624892756343) (h:=125919331089) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_4_4_3 (hi : 43629≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 4) :
    covered 4 4 Δ ϵ := by
  exact box_sound (a:=159312) (w:=72155) (zCap:=20238) (P:=33808) (y:=25026) (m:=149050)
    (e:=4042) (c:=149) (U:=12418953534346651125) (f:=14827617673261479) (δ:=12613114644584908528) (h:=169688617782) (by decide +kernel) hi hl hg

theorem band_4_4 (hδ : Δ≤71739) (hg : ϵ≤reach 4) : covered 4 4 Δ ϵ := by
  by_cases hx0 : Δ≤10680
  · exact corner_4_4_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤24902
  · exact corner_4_4_1 (by omega) hx1 hg
  by_cases hx2 : Δ≤43628
  · exact corner_4_4_2 (by omega) hx2 hg
  exact corner_4_4_3 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_5_0_0 (hi : 0≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 5) :
    covered 5 0 Δ ϵ := by
  exact box_sound (a:=160421) (w:=72825) (zCap:=20272) (P:=33996) (y:=25894) (m:=147509)
    (e:=4227) (c:=1164) (U:=12493388848423632198) (f:=7676762770073745) (δ:=13002878834524917217) (h:=1347088193602) (by decide +kernel) hi hl hg

theorem band_5_0 (hδ : Δ≤71739) (hg : ϵ≤reach 5) : covered 5 0 Δ ϵ := by
  exact corner_5_0_0 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_5_1_0 (hi : 0≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 5) :
    covered 5 1 Δ ϵ := by
  exact box_sound (a:=159473) (w:=71780) (zCap:=19962) (P:=33668) (y:=24855) (m:=147903)
    (e:=4166) (c:=734) (U:=12145855500074953144) (f:=7884741782130700) (δ:=12491743262580377166) (h:=812103378745) (by decide +kernel) hi hl hg

theorem band_5_1 (hδ : Δ≤71739) (hg : ϵ≤reach 5) : covered 5 1 Δ ϵ := by
  exact corner_5_1_0 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_5_2_0 (hi : 0≤Δ) (hl : Δ≤20151) (hg : ϵ≤reach 5) :
    covered 5 2 Δ ϵ := by
  exact box_sound (a:=161339) (w:=71924) (zCap:=20935) (P:=33771) (y:=26873) (m:=131776)
    (e:=3255) (c:=3253) (U:=10897289941862973550) (f:=55721984544548936) (δ:=12590353459346114280) (h:=3613562535314) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_5_2_1 (hi : 20152≤Δ) (hl : Δ≤46420) (hg : ϵ≤reach 5) :
    covered 5 2 Δ ϵ := by
  exact box_sound (a:=157028) (w:=70391) (zCap:=20510) (P:=33088) (y:=24991) (m:=128787)
    (e:=3183) (c:=3180) (U:=9970370035152214180) (f:=51008745872584405) (δ:=11545783432876203565) (h:=3307909697853) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_5_2_2 (hi : 46421≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 5) :
    covered 5 2 Δ ϵ := by
  exact box_sound (a:=162941) (w:=71825) (zCap:=19690) (P:=33645) (y:=24423) (m:=133972)
    (e:=3275) (c:=3275) (U:=11218469236148195569) (f:=56714556894570610) (δ:=12997496218222909736) (h:=3677930706817) (by decide +kernel) hi hl hg

theorem band_5_2 (hδ : Δ≤71739) (hg : ϵ≤reach 5) : covered 5 2 Δ ϵ := by
  by_cases hx0 : Δ≤20151
  · exact corner_5_2_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤46420
  · exact corner_5_2_1 (by omega) hx1 hg
  exact corner_5_2_2 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_5_3_0 (hi : 0≤Δ) (hl : Δ≤20151) (hg : ϵ≤reach 5) :
    covered 5 3 Δ ϵ := by
  exact box_sound (a:=153152) (w:=68285) (zCap:=18965) (P:=31932) (y:=25239) (m:=139980)
    (e:=3854) (c:=642) (U:=9893818306834883892) (f:=11271960583185935) (δ:=10208127233976038760) (h:=601987641009) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_5_3_1 (hi : 20152≤Δ) (hl : Δ≤46420) (hg : ϵ≤reach 5) :
    covered 5 3 Δ ϵ := by
  exact box_sound (a:=162206) (w:=73195) (zCap:=20209) (P:=34224) (y:=26729) (m:=149146)
    (e:=4120) (c:=683) (U:=12879824275580867344) (f:=14656305878467260) (δ:=13295846176990795758) (h:=782731179423) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_5_3_2 (hi : 46421≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 5) :
    covered 5 3 Δ ϵ := by
  exact box_sound (a:=156761) (w:=71178) (zCap:=19693) (P:=33284) (y:=24947) (m:=144895)
    (e:=4005) (c:=659) (U:=11494080463953478885) (f:=12990049149644390) (δ:=11869078541135672206) (h:=693743469601) (by decide +kernel) hi hl hg

theorem band_5_3 (hδ : Δ≤71739) (hg : ϵ≤reach 5) : covered 5 3 Δ ϵ := by
  by_cases hx0 : Δ≤20151
  · exact corner_5_3_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤46420
  · exact corner_5_3_1 (by omega) hx1 hg
  exact corner_5_3_2 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_5_4_0 (hi : 0≤Δ) (hl : Δ≤20151) (hg : ϵ≤reach 5) :
    covered 5 4 Δ ϵ := by
  exact box_sound (a:=163197) (w:=72750) (zCap:=20509) (P:=34287) (y:=25958) (m:=146885)
    (e:=3944) (c:=964) (U:=12598021809729428778) (f:=23029158966546361) (δ:=13182597644602186815) (h:=1142040506612) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_5_4_1 (hi : 20152≤Δ) (hl : Δ≤46420) (hg : ϵ≤reach 5) :
    covered 5 4 Δ ϵ := by
  exact box_sound (a:=157398) (w:=70576) (zCap:=19305) (P:=33268) (y:=25558) (m:=142684)
    (e:=3844) (c:=894) (U:=11137712280583309094) (f:=19335900986629438) (δ:=11638225954479801274) (h:=958887912088) (by decide +kernel) hi hl hg

set_option maxHeartbeats 90000000 in
theorem corner_5_4_2 (hi : 46421≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 5) :
    covered 5 4 Δ ϵ := by
  exact box_sound (a:=131805) (w:=60188) (zCap:=17068) (P:=28178) (y:=21449) (m:=120022)
    (e:=3249) (c:=788) (U:=5736847635384868003) (f:=10421599196988549) (δ:=6011645635496974757) (h:=516818197483) (by decide +kernel) hi hl hg

theorem band_5_4 (hδ : Δ≤71739) (hg : ϵ≤reach 5) : covered 5 4 Δ ϵ := by
  by_cases hx0 : Δ≤20151
  · exact corner_5_4_0 (by omega) hx0 hg
  by_cases hx1 : Δ≤46420
  · exact corner_5_4_1 (by omega) hx1 hg
  exact corner_5_4_2 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_6_9_0 (hi : 0≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 6) :
    covered 6 9 Δ ϵ := by
  exact box_sound (a:=151955) (w:=68564) (zCap:=19030) (P:=31931) (y:=23778) (m:=126474)
    (e:=4102) (c:=4102) (U:=8961895148777545692) (f:=91243864849187968) (δ:=10330542679483712855) (h:=3828744939198) (by decide +kernel) hi hl hg

theorem band_6_9 (hδ : Δ≤71739) (hg : ϵ≤reach 6) : covered 6 9 Δ ϵ := by
  exact corner_6_9_0 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_7_9_0 (hi : 0≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 7) :
    covered 7 9 Δ ϵ := by
  exact box_sound (a:=158891) (w:=70735) (zCap:=19576) (P:=33500) (y:=24052) (m:=129024)
    (e:=4263) (c:=4263) (U:=10229377465781582719) (f:=85342576343807012) (δ:=12021557895645639927) (h:=4232229204062) (by decide +kernel) hi hl hg

theorem band_7_9 (hδ : Δ≤71739) (hg : ϵ≤reach 7) : covered 7 9 Δ ϵ := by
  exact corner_7_9_0 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_8_9_0 (hi : 0≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 8) :
    covered 8 9 Δ ϵ := by
  exact box_sound (a:=150587) (w:=66383) (zCap:=16759) (P:=32025) (y:=21102) (m:=121488)
    (e:=4015) (c:=3635) (U:=7810503739463559788) (f:=57377017770137658) (δ:=9417047979974057555) (h:=3283139291962) (by decide +kernel) hi hl hg

theorem band_8_9 (hδ : Δ≤71739) (hg : ϵ≤reach 8) : covered 8 9 Δ ϵ := by
  exact corner_8_9_0 (by omega) hδ hg

set_option maxHeartbeats 90000000 in
theorem corner_9_9_0 (hi : 0≤Δ) (hl : Δ≤71739) (hg : ϵ≤reach 9) :
    covered 9 9 Δ ϵ := by
  exact box_sound (a:=140681) (w:=59249) (zCap:=13054) (P:=28758) (y:=17874) (m:=108430)
    (e:=3583) (c:=3582) (U:=5097937291076111357) (f:=35662157264186458) (δ:=6381765157682790103) (h:=2312685674634) (by decide +kernel) hi hl hg

theorem band_9_9 (hδ : Δ≤71739) (hg : ϵ≤reach 9) : covered 9 9 Δ ϵ := by
  exact corner_9_9_0 (by omega) hδ hg


theorem ranges (hn : n≠0) (hm : n≤9) (hs : (n≤5 ∧ r≤4) ∨ (6≤n ∧ r=9))
    (hδ : Δ≤71739) (hg : ϵ≤reach n) : covered n r Δ ϵ := by
  rcases hs with ⟨h₀,h₁⟩|⟨h₀,rfl⟩
  · have hp : 1≤n := by omega
    interval_cases n <;> interval_cases r
    · exact band_1_0 hδ hg
    · exact band_1_1 hδ hg
    · exact band_1_2 hδ hg
    · exact band_1_3 hδ hg
    · exact band_1_4 hδ hg
    · exact band_2_0 hδ hg
    · exact band_2_1 hδ hg
    · exact band_2_2 hδ hg
    · exact band_2_3 hδ hg
    · exact band_2_4 hδ hg
    · exact band_3_0 hδ hg
    · exact band_3_1 hδ hg
    · exact band_3_2 hδ hg
    · exact band_3_3 hδ hg
    · exact band_3_4 hδ hg
    · exact band_4_0 hδ hg
    · exact band_4_1 hδ hg
    · exact band_4_2 hδ hg
    · exact band_4_3 hδ hg
    · exact band_4_4 hδ hg
    · exact band_5_0 hδ hg
    · exact band_5_1 hδ hg
    · exact band_5_2 hδ hg
    · exact band_5_3 hδ hg
    · exact band_5_4 hδ hg
  interval_cases n
  · exact band_6_9 hδ hg
  · exact band_7_9 hδ hg
  · exact band_8_9 hδ hg
  · exact band_9_9 hδ hg

end Scalar7109.Window
end
end ScalarSchedule

section Scalar7101
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

open Aster71
noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Scalar7109.Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Aster71.Bevel Aster71.Bevel.Flat


open Scalar7109.Plane

theorem slope_reject (g : Source ρ fam R E) (h : Rich fam jets R H 19900000000000000)
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hd : Fits fam 131071) : False := by
  obtain ⟨hp,hs,hl,D,hD,hk,ha,hb'⟩ := positive_common g h hb hu hd
  refine power_reject h g hd hb hu hp hs hl ?_
  intro μ hh
  by_contra! hv
  have hl₀ := altitude_degree 131071 h.prime.ne_zero
  rw [hb] at hl₀
  obtain ⟨Δ,hΔ⟩ := Nat.exists_eq_add_of_le (show 1310710 ≤ altitude 131071 H from hl₀)
  have hδ : Δ≤71739 := by omega
  have hin := grid_inj ρ
  have hc := IRSProfile.card_index
  have hn := Plane.narrow hin hc hh hs hΔ hv
  have hcs := fun i => Plane.constraints hu hp (hh i)
  have hz := Plane.ridge_zero hin hc hcs hn hΔ hv
  have hder : pderiv 3 H ≠ 0 := by
    intro hzero
    apply h.full.derivative
    rw [pderiv_map,hzero,map_zero]
  obtain ⟨ht,r,F,hpick⟩ := Plane.select h.prime hb hu hp hder hΔ hn hz hD hk ha hb'
  obtain ⟨ϵ,hϵ⟩ := Nat.exists_eq_add_of_le (Plane.alt_lower hD.ne_zero)
  have hdeg : D.natDegree≤9 := by omega
  have he : ϵ≤Window.reach D.natDegree := by unfold Window.reach;omega
  obtain ⟨σ,hσ,hpr,hbill⟩ := hpick.aggregate hin hn hz hu hp hh hD hk hdeg ha hb' hϵ
  have cert := Window.ranges hk hdeg hpick.sector hδ he
  refine weighted_reject h g hd hb hu hp hs hh (Plane.divides_partial hu hp ha hb')
    (d₀:=Window.grant D.natDegree ϵ) hϵ.ge (fun i _ => hpr i)
    (width:=fun _ => D.natDegree) (weight:=Plane.toll r D.natDegree) hσ hbill ?_
  rw [hΔ]
  exact cert
end Scalar7109.Contact
end

noncomputable section
namespace Scalar7109
open Koala73.Protocol
open Scalar7109.Layers Scalar7109.Contact
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem scalar_false (fam : Family) (hcount : 24720000000000000 = fam.labels.card)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) : False := by
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨F,hF,ha⟩ := Contact.new_seed (E:=E) ρ fam hcount hdeg
  obtain ⟨g⟩ := Contact.realized (E:=E) Biv.sources ρ fam hdeg
  refine Raw.scalar_exclusion hF g Tests.complete ?_ ?_ ?_
  · intro H h hb hu
    exact Contact.slope_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h hb hu (fun _ hz => hdeg hz)
  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Window.terminal11
  · intro H h hb hu
    refine Contact.grid_reject (ρ:=ρ) ⟨hF,ha,⟨g⟩⟩ h ?_ (le_refl 131071) (fun _ hz => hdeg hz)
    rw [hb,hu]
    exact Window.terminal5

end Scalar7109
end

section
namespace Koala7101.Protocol
open Polynomial ProximityPrize.Benchmark FrobeniusLocator
noncomputable section
private theorem small_deg {f : Polynomial K} (hf : f.degree < (P1.k : WithBot ℕ)) :
    f.natDegree ≤ 131071 := by
  by_cases hz : f = 0
  · simp [hz]
  have a : f.natDegree < 131072 := (natDegree_lt_iff_degree_lt hz).mpr hf
  omega
theorem separating_point (s : Finset (Polynomial K))
    (hs : s.card ≤ countBudget + 1)
    (hd : ∀ f ∈ s, f.degree < (P1.k : WithBot ℕ)) :
    ∃ z : K, (∀ i : I, P1.node i ≠ z) ∧ Set.InjOn (fun f => eval z f) (s : Set (Polynomial K)) := by
  classical
  let bad (p : Polynomial K × Polynomial K) := (p.1 - p.2).roots.toFinset
  let collision := (s ×ˢ s).biUnion bad
  let nodes : Finset K := Finset.univ.image P1.node
  have hcol : collision.card ≤ s.card * s.card * 131071 := by
    rw [← Finset.card_product]
    refine Finset.card_biUnion_le_card_mul _ _ _ ?_
    intro p hp
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le _ _).trans (max_le (small_deg (hd _ hu)) (small_deg (hd _ hv)))))
  have hnodes : nodes.card ≤ 262144 :=
    Finset.card_image_le.trans (le_of_eq (Finset.card_univ.trans IRSProfile.card_index))
  have hsmall : (collision ∪ nodes).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, Sol1.C64.native_field_card]
    exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (hcol.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hs))) hnodes))
      (by decide +kernel)
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨z, fun i hi => hz (Finset.mem_union.mpr (Or.inr
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))), ?_⟩
  intro f hf g hg hfg
  by_contra hne
  apply hz
  refine Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
    ⟨(f,g), Finset.mem_product.mpr ⟨hf,hg⟩, ?_⟩))
  change z ∈ (f-g).roots.toFinset
  rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hne), IsRoot.def, eval_sub]
  exact sub_eq_zero.mpr hfg
end
end Koala7101.Protocol
end

noncomputable section
namespace Koala7101.Protocol
open Polynomial ProximityPrize.Benchmark FrobeniusLocator Koala73.Slices.Orbit
open scoped Classical
abbrev mereScalarCap : ℕ := 24719999999999999
theorem scalar_list : CJ0.ScalarList A mereScalarCap := by
  intro w
  have hfin : (CJ0.close A w).Finite :=
    (ReedSolomon.closePolynomialSet_finite_and_ncard_mul_choose_le CJ0.node w
      (show CJ0.k ≤ A by decide)).1
  refine ⟨hfin, ?_⟩
  by_contra! h
  obtain ⟨s,ss,hs⟩ := Finset.exists_subset_card_eq
    (show mereScalarCap + 1 ≤ hfin.toFinset.card by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact h)
  have hs' : ∀ f ∈ s, f ∈ CJ0.close A w := fun f hf => hfin.mem_toFinset.mp (ss hf)
  obtain ⟨z, _, hi⟩ := separating_point s (by rw [hs];decide) (fun f hf => (hs' _ hf).1)
  let t := s.image (eval z)
  have ht : t.card = mereScalarCap+1 := (Finset.card_image_of_injOn hi).trans hs
  have hu : ∀ x ∈ t, ∃ f ∈ s, eval z f = x := fun _ hx => Finset.mem_image.mp hx
  choose! g hg he using hu
  have hn : Set.InjOn g (t : Set K) := by
    intro x hx y hy heq
    rw [← he x hx,← he y hy,heq]
  have hd : ∀ x ∈ t, (g x).natDegree ≤ 131071 := by
    intro x hx
    by_cases hz : g x = 0
    · simp [hz]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (hs' _ (hg _ hx)).1 :
      (g x).natDegree < 131072)
  have hm : ∀ x ∈ t, 178344 ≤ (marks w (g x)).card :=
    fun x hx => (hs' _ (hg x hx)).2
  let fam : Aster71.Family := ⟨w,g,t,by rw [ht]; decide,hm,
    fun {x} hx => (hd x hx).trans (by decide),hn⟩
  exact Scalar7109.scalar_false fam ht.symm (fun {x} hx => hd x hx)
end Koala7101.Protocol
end
end Scalar7101
