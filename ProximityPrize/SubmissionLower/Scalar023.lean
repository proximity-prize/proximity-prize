import ProximityPrize.SubmissionLower.ScalarJointRamp
import ProximityPrize.SubmissionLower.SurfacePersist
import ProximityPrize.SubmissionLower.PlaneCurve
import ProximityPrize.SubmissionLower.Scalar020
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
set_option linter.all false
set_option Elab.async false

section AgMerge_ScalarJointRows
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000

section

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : ListFamily} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : ListRate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Graph
open Projection
variable {G : Graph E} {c : ℚ}

theorem Bounded.test_list [CharP E p] [Infinite E] (h : G.Bounded s v)
    (hB : B.S = four s) (hv : B.T = three v) (hs : s ≤ 18)
    (h₀ : 2000000 < p)
    (hh : Heavy B P T j s v l c r.graph)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n)
    (hJ : ListJetData f ι u d j T i n)
    (hm : ∀ z ∈ T, (G.motion d).Regular d (j z))
    (hG : G.eqn ∈ P) (hu : G.A ∉ P)
    (hf : ∃ I : Ideal (MvPolynomial Coord E),
      I.IsPrime ∧ I ≤ P ∧ G.eqn ∈ I ∧ (G.motion d).check_list d basis ι u n r.x ∉ I) :
    Tangent ((G.motion d).differential d) P ∧
      (G.motion d).check_list d basis ι u n r.x ∈ P := by
  have h₁ : (G.motion d).Small B.S s := by rw [hB];exact h.ordinary d
  have h₂ : (G.motion d).Small B.T v := by rw [hv];exact h.index d
  have ht := hh.singular_graph_list hr hn hJ hm rfl h₁ h₂
  refine ⟨?_,ht 0 (by decide)⟩
  have hq := base_dim hh.prime hh.dim_eq hG (by rwa [G.pd_eqn])
  let _ := hh.prime
  have hp : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨q,_,he⟩ := prime_surface hp hq
  obtain ⟨hd,hx,hx',_,_,_,hg,_⟩ := hr.bounds
  by_cases hdeg : q.totalDegree ≤ 31500
  · apply h.extend hh.prime hG hu he
    have hw : 0 < s := (h.pos.trans_le h.wide)
    have hv' := h.pos
    have hcost : Tariff B s v (Projection.lower E q) 63000 := by
      have hb : (Projection.lower E q).totalDegree ≤ 31500 := (totalDegree_rename_le _ _).trans hdeg
      constructor
      · rw [hB]
        exact (weight_ordinary (k:=s) (fun i => by fin_cases i <;> simp [four] <;> omega) _).mono
          (Nat.mul_le_mul_right _ (by omega))
      · rw [hv]
        apply (weight_ordinary (k:=2*v) (fun i => by fin_cases i <;> simp [three] <;> omega) _).mono
        rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
    have hq' : Projection.lower E q ∈ P :=
      show q ∈ Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
    apply hh.contains ((Motion.controlled h₁ h₂ hm).deriv hcost) (t:=1) (by decide) (by omega)
    intro z hz
    exact (Motion.controlled h₁ h₂ hm).samples z hz _ (thick_one.mpr (hh.sites z hz _ hq'))
  have hy : basis.d ≤ r.x := by omega
  apply h.transverse hh.prime hG hu he ((h.ordinary d).check_list _ basis ι u hy hn) ht (by omega) _ hf
  have hn' : r.x*r.x+2*r.x-basis.d*basis.d ≤ 36798*36798+2*36798 :=
    (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul hx' hx') (Nat.mul_le_mul_left _ hx'))
  have hmax := Nat.mul_le_mul hn' hs
  omega

end Graph
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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

theorem ListJetData.assemble
    (h : ListJetData f ι u d j₀ T i₀ n) (hM : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (j₀ z))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hp : D.IsPrime) (ht : 1<T.card) (hs : ∀ z ∈ T,j₀ z ∈ MvPolynomial.zeroLocus E D)
    (htan : Tangent (M.differential d) D)
    (hsep : M.differential d M.D-M.D*M.R ∈ D)
    (hcheck : M.check_list d b ι u n r.x ∈ D) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), D = RingHom.ker φ ∧
      Nonempty (ListReconstruction φ b ι u M d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point D hp
  obtain ⟨z,hz,y,hy,he⟩ := Finset.one_lt_card.mp ht
  have hD : φ M.D ≠ 0 := by
    intro h'
    exact (hreg z hz).unit (by rw [←MvPolynomial.aeval_eq_eval];exact hs z hz _ h')
  rw [RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hsep
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh htan hD hsep
  have hm : ∀ a, φ (MvPolynomial.X M.value) ≠ baseMap φ a := by
    rw [hM]
    intro a ha
    have hx : MvPolynomial.X 0-MvPolynomial.C a ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr ha
    have h' (x : K) (hx' : x ∈ T) : j₀ x 0 = a := by
      have hl := hs _ hx' _ hx
      rwa [MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
        sub_eq_zero] at hl
    exact he (h.values hz hy ((h' z hz).trans (h' y hy).symm))
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨a,ha,ha',q,hq,hq'⟩ := hδ.pair_list (b:=b) h.constant h.unit
    h.char h.fresh hm (by omega : b.d < r.x) hn (RingHom.mem_ker.mp hcheck)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,a,ha,ha',q,hq,hq'⟩⟩⟩

theorem graph_load_list (hb : PhysicalBase k d ι n)
    (g : ListReconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
    (h : ListJetData f ι (ν Polynomial.X) d j₀ T 2 n)
    (hreg : ∀ z ∈ T,(G.motion d).Regular d (j₀ z))
    (hr : r.Valid b.d) (hx : G.Bounded s v₀) (hv : v₀ ≤ 4)
    (hB : B₀.S = four s) (hV : B₀.T = three v₀) (ha : 2*s ≤ B₀.a) (hb' : 2*v₀ ≤ B₀.b)
    (hG : G.eqn ∈ RingHom.ker φ) (hG' : ListShortEq k G.law)
    (hs : ∀ z ∈ T,j₀ z ∈ MvPolynomial.zeroLocus E (RingHom.ker φ))
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ RingHom.ker φ →
      G.eqn ∈ I → (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1)
    (hm : dim (RingHom.ker φ) = m+1) (h₂ : m=1 ∨ m=2)
    {c : ℚ} (hc : 95000/2*(64000/2:ℚ)^m ≤ c) :
    Cap (load (RingHom.ker φ) T j₀ (fun _ => 1)) (m+1)
      (c*coeff (B₀.chart E) (RingHom.ker φ) (m+1)) := by
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hseen : ∀ z ∈ T,Sees φ (G.motion d) g.deriv (j₀ z) :=
    fun z hz => Graph.sees g.orbit hG (hs z hz) (hreg z hz).unit
  have hn := hb.length
  have hx' := hr.bounds.2.2.1
  have hg := g.covered (lifted E) hbase h rfl hreg hseen hs hx' (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp := RingHom.ker_isPrime φ
  have hl : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hv' := hx.pos
  have ht := hx.wide
  have hw (i : Coord) (hi : i ≠ 0) : 1 ≤ three v₀ i := by
    fin_cases i
    · contradiction
    · exact le_rfl
    · exact (by decide : 1 ≤ 2)
    · exact hv'
  have hk := g.graph_rank hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
    (hx.index d) hw hx.pos hG hG' hcut hm (e:=3/2*L) (by change L<3/2*L;linarith)
    (a:=(3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m / ((m+1:ℕ):ℚ))
    (by rw [mul_div_cancel₀ _ (by positivity)])
  apply hg.mass hp hm (by omega) _ hk
  · refine graph_load_aux hx.pos hv hl h₂ ?_ hc
    refine Box.grow_coeff (by split <;> decide) ?_ ?_ hm
    · intro i
      apply le_trans _ ha
      rw [hB]
      exact Nat.mul_le_mul (by split <;> decide) (by fin_cases i <;> simp [four] <;> omega)
    · intro i
      apply le_trans _ hb'
      rw [hV]
      fin_cases i <;> simp [three] <;> split_ifs <;> omega
  intro z hz
  have hsep : MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 G.eqn) ≠ 0 := by
    rw [G.pd_eqn]; exact (hreg z hz).unit
  rcases h₂ with rfl | rfl
  · exact regular_two hp hm (hs z hz) hG hsep
  exact ⟨0,regular_three (hs z hz) hG hsep⟩

end Aster71
end
end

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

def singlePrice (r : ListRate) (m : ℕ) := ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^m

theorem price_ge_list (hr : r.Valid b.d) (m : ℕ) : 95000/2*(64000/2:ℚ)^m ≤ singlePrice r m := by
  have hc : (95000:ℚ) ≤ r.c := by exact_mod_cast hr.bounds.2.2.2.1
  have hg : (64000:ℚ) ≤ r.graph := by exact_mod_cast hr.bounds.2.2.2.2.2.2.1
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    (by positivity) (by positivity)

theorem one_le_price_list (hr : r.Valid b.d) (m : ℕ) : 1 ≤ singlePrice r m :=
  le_trans (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by norm_num))) (price_ge_list hr m)

structure ListBoard (k : Type) [Field k] [Algebra (Polynomial k) E]
    {f : ListFamily} (b : f.Basis) (ι : K →+* E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (T : Finset K) (n : ℕ) (r : ListRate) (G : Graph E)
    (B : Box Coord) (s v : ℕ) (R : MvPolynomial Coord E) : Prop where
  physical : PhysicalBase k d ι n
  jet : ListJetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 n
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
  short : ListShortEq k G.law

namespace ListBoard
variable (h : ListBoard k b ι d j₀ T n r G B₀ s v₀ R)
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
  have H := (G.motion d).onCurve_list h.regular hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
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
    (hch : (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∈ D)
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ D →
      G.eqn ∈ I → (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1) :
    Cap (load D U j₀ (fun _ => 1)) (m+1) (singlePrice r m*coeff (B₀.chart E) D (m+1)) := by
  have hG := hD (Ideal.mem_span_singleton.mpr h.prime.factor)
  have hJ := h.jet.sub hu (le_refl 2)
  have hr (z : K) (hz : z ∈ U) := h.regular z (hu hz)
  have hv : (G.motion d).differential d (G.motion d).D-
      (G.motion d).D*(G.motion d).R ∈ D := by
    rw [G.diff_denom,sub_right_comm,sub_self,zero_sub]
    exact D.neg_mem hG
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := hJ.assemble (M:=G.motion d) rfl hr h.rate h.length hp ht hs htan hv hch
  exact graph_load_list h.physical g hJ hr h.rate h.bounds h.index h.horiz h.vert h.left h.right
    hG h.short hs hcut hd hh (price_ge_list h.rate m)

theorem surface [CharP E 2130706433]
    (hf : (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R}) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (singlePrice r 1) := by
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hs (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  by_cases ht : U.card ≤ 1
  · exact load_unit hd (le_trans (by exact_mod_cast ht) (one_le_price_list h.rate 1))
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
    simpa [singlePrice,U] using hh
  obtain ⟨htan,hch⟩ := h.bounds.test_list h.horiz h.vert h.deg (p:=2130706433) (by decide)
    hb h.rate h.length (h.jet.sub hu (le_refl 2)) (fun z hz => h.regular z (hu hz)) hG hA
    ⟨_,Ideal.isPrime_span_singleton_of_prime h.prime.prime,hD,Ideal.mem_span_singleton.mpr h.prime.factor,hf⟩
  apply hh
  apply h.singular (m:=1) hu hD hp hd (Or.inl rfl) (by omega) hs htan hch
  intro I hi hi' hg hF
  exact prime_second h.prime.prime (h.prime.minimal I hi (fun e => hA (hi' e)) hg) hf hF

end ListBoard
end Graph
end Aster71
end
end

section
namespace Aster71.Graph

theorem price_max_list {d : ℕ} {r : ListRate} (hr : r.Valid d) :
    ((r.c+1:ℚ)/2)*((r.graph:ℚ)/2)^2 ≤ 517800000000000/8 := by
  have hh : (r.c+1:ℚ)*r.graph*r.graph ≤ 517800000000000 := by
    exact_mod_cast hr.charges.2.2.2.1
  linarith only [hh]

end Aster71.Graph
end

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

theorem dim_eq : dim (Ideal.span {R}) = 3 := by
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one h.prime.prime.ne_zero
    (Ideal.isPrime_span_singleton_of_prime h.prime.prime).ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hd
  exact Nat.succ.inj hd

theorem volume [CharP E 2130706433] :
    Cap (load (Ideal.span {R}) T j₀ (fun _ => 1)) 3
      (singlePrice r 2 * coeff (B₀.chart E) (Ideal.span {R}) 3) := by
  have hp := Ideal.isPrime_span_singleton_of_prime h.prime.prime
  by_cases ht : T.card ≤ 1
  · exact load_unit h.dim_eq (le_trans (by exact_mod_cast ht) (one_le_price_list h.rate 2))
  by_cases hf : (G.motion d).check_list d b ι (ν Polynomial.X) n r.x ∈ Ideal.span {R}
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
  have hfee : Tariff B₀ s v₀ ((G.motion d).check_list d b ι (ν Polynomial.X) n r.x) (r.wt b.d) :=
    ⟨h.first.check_list _ _ _ _ h' h.length,h.second.check_list _ _ _ _ h' h.length⟩
  have hw : 18257 < r.x := by omega
  have hc := h.rate.charges.2.1
  generalize hδ : (18257:ℕ) = δ₁ at hw hc
  have hcheck := h.jet.check_list h.regular rfl b hδ hw.le h.length
  have hs : singlePrice r 1 * ((r.wt b.d:ℚ)/2) ≤ ↑(r.x-δ₁:ℕ)*singlePrice r 2 := by
    have h₀ : singlePrice r 2 = singlePrice r 1 * ((r.graph:ℚ)/2) := by unfold singlePrice;ring
    rw [h₀,mul_left_comm (↑(r.x-δ₁:ℕ):ℚ)]
    apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_price_list h.rate 1))
    rw [←mul_div_assoc,←Nat.cast_mul]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw [mul_comm];omega))
      (by norm_num)
  exact hh.uniform (d:=3) (l:=r.x-δ₁) (le_trans zero_le_one (one_le_price_list h.rate 1)) (by decide)
    le_rfl hp h.dim_eq hf (hfee.allowed (by decide : 0<2) h.left h.right)
    (fun z hz => Ideal.mem_sup_right (hcheck _ hz)) (by omega) hs

theorem count [CharP E 2130706433] :
    (T.card:ℚ) ≤ 517800000000000/8 * coeff (B₀.chart E) (Ideal.span {R}) 3 * 6 := by
  apply le_trans (cap_points (d:=3) (by simp) h.sites h.volume)
  rw [show Nat.factorial 3 = 6 by decide,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (price_max_list h.rate) (coeff_nonneg h.dim_eq.le)) (by norm_num)

end ListBoard
end Graph
end Aster71
end
end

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

open Census

theorem regular_count_list [CharP E 2130706433]
    (hp : PhysicalBase k d ι n)
    (hj : ListJetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hb : G.Bounded s v₀) (hs : s ≤ 18) (hv : v₀ ≤ 4)
    (he : ∀ z ∈ T,eval (j₀ z) G.law = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) G.A ≠ 0)
    (hshort : ListShortEq k G.law)
    (h₁ : firstCost s v₀ ≤ e)
    (h₂ : G.a ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e) :
    (T.card:ℚ) ≤ 517800000000000*e := by
  rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
  · have h₀ : (v₀:ℚ) ≤ s := by exact_mod_cast hb.wide
    have hn : 0 ≤ e := le_trans (by
      unfold firstCost
      linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v₀:ℚ)),
        (show (0:ℚ) ≤ (v₀:ℚ)^3 by positivity)]) h₁
    rw [ht,card_empty,Nat.cast_zero]
    positivity
  have hd : ∀ y ∈ T,eval (G.point (j₀ y)) G.A ≠ 0 := by
    intro y hy
    rw [G.keep G.lower];exact ha y hy
  obtain ⟨R,hR⟩ := component (G.eval_eqn (he _ hz)) (hd _ hz)
  let B₀ := graphBox s v₀ hb.pos hb.wide
  have hh : Doubled B₀ s v₀ := ⟨hb.wide,hb.pos,rfl,rfl,rfl,rfl⟩
  have hc : ListBoard k b ι d (G.point ∘ j₀) T n r G B₀ s v₀ R :=
    ⟨hp,G.jet_list hj,hr,hb,hs,hv,rfl,rfl,le_rfl,le_rfl,
      fun y hy => G.regular (hj.aligned _ hy) (he _ hy) (ha _ hy),
      fun y hy => hR.sites (G.eval_eqn (he _ hy)) (hd _ hy),hR,hshort⟩
  have hl : coeff (B₀.chart E) (Ideal.span {R}) 3 * 6 / 8 ≤ e := by
    by_cases hx : G.a = 0
    · exact (hh.first_cost hR hx).trans h₁
    exact (hh.second_cost hR hb (hb.high hx)).trans (h₂ hx (hb.high hx))
  linarith only [hc.count,hl]

end Graph
end Aster71
end
end
end AgMerge_ScalarJointRows

section AgMerge_Scalar021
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
  if v ≤ s ∧ 25 ≤ v ∧ s ≤ 438 ∧ 77750 ≤ Trace.slim s v then Trace.slim s v * 74968 + 117300 else 7660000000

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
  have hpos : 0 < (Trace.slim s v₀:ℚ) := by
    exact_mod_cast (show 0 < Trace.slim s v₀ by have := (Trace.slim_base s v₀).1; omega)
  let A : ℚ := if v₀ ≤ s ∧ 25 ≤ v₀ ∧ s ≤ 438 ∧ 77750 ≤ Trace.slim s v₀ then ((Trace.slim s v₀:ℚ)*74968)/6^2 else C₀*((r.surface:ℚ)/6)
  have hc' : (r.c:ℚ)+1 ≤ 117300 := by exact_mod_cast (show r.c+1 ≤ 117300 by have := hr.tight;omega)
  have ha' : C₀*(49584/6) ≤ A := by
    unfold A
    split
    · rename_i hcost
      have hmin : (77750:ℚ) ≤ Trace.slim s v₀ := by exact_mod_cast hcost.2.2.2
      unfold C₀
      linarith only [hc',hmin]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by exact_mod_cast (show 49584 ≤ r.surface from ht)) (by norm_num)) (by unfold C₀;positivity)
  have hent : A+C₀*(1/6) ≤ (stripFee s v₀:ℚ)/6^2 := by
    unfold stripFee A
    split
    · unfold C₀;push_cast;linarith only [hc']
    exact hr.scalar_end (l:=6)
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
  have he : Heavy B₀ P U j₀ s v₀ 6 C₀ 49584 :=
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
    have he' : Heavy B₀ P S j₀ s v₀ 6 C₀ 49584 :=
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
      have hg : PlaneStable P S b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R 49584 :=
        ⟨he',hj',h₃,hbase,hsep,hreg,h₁,h₂,htan,hsing⟩
      refine hg.closed le_rfl hι hd.deriv hd.char hr (by omega) hd.upper hs.index (by decide)
        (by decide) hs.second ?_ hs.vertical hR
        (chart_two hbase hR hm.prime (outside hm.prime (ha.silent (by decide))) h₃
          (Or.inl (Plane.short_top k)))
      intro i
      rw [hs.first,mul_one]
      exact hwidth
    apply hneq
    by_cases hsp : v₀ ≤ s ∧ 25 ≤ v₀ ∧ s ≤ 438 ∧ 77750 ≤ Trace.slim s v₀
    · have hc₂ := Trace.scalar_rate hj' hs hι hd.deriv hd.char hr (by omega) hd.upper (by decide)
        (by decide) hwidth hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2 hprime hdim h₃ htan h₁ h₂ hreg hbase hm.prime
        (hm.law.ordinary.trans hdeg) hR ha (fun z hz => (mem_filter.mp hz).2) hneq
      have hm' : ((Trace.slim s v₀:ℚ)/(6:ℚ))*(r.surface/6) ≤ A := by
        rw [show A = ((Trace.slim s v₀:ℚ)*74968)/6^2 from if_pos hsp]
        linarith only [mul_le_mul_of_nonneg_left
          (show (r.surface:ℚ) ≤ 74968 by exact_mod_cast hr.ceiling) hpos.le]
      have heavy : Heavy B₀ P S j₀ s v₀ 6 ((Trace.slim s v₀:ℚ)/(6:ℚ)) r.surface :=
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

theorem Model.narrowIndex
    (hm : Model B₀ R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n) (hR : ShortEq k R)
    (hvar : i₀ ∈ R.vars) (ha : active R i₀) (hi : i₀ < 3)
    (ht : T.Nonempty) (he : ∀ z ∈ T,eval (j₀ z) R = 0)
    (hs : Speeds B₀ 6 s v₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(u₀-i₀.val)+1 ≤ v₀)
    (hdeg : b₀ ≤ 229) :
    (T.card:ℚ) ≤ ((stripFee s v₀:ℚ)/(6:ℚ)^2) * mixed B₀.a B₀.b b₀ u₀ 1 3 := by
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
  have hf : MvPolynomial.X 3 ∈ B₀.frame E 1 3 := by
    rw [B₀.mem_frame,hs.first,hs.second]
    exact ⟨WeightCap.var _,WeightCap.var _⟩
  have hh := hm.portion_bound hscene (outside hm.prime (ha.silent hi)) hf
  simpa [freeze,hi.not_ge] using hh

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
  margin : 117300*costM b u s (a+3) (w+3)*τ*(density f n + κ/2) ≤ ε^2*f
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
  apply le_trans _ (show 117300*charge B l b u (a+3) (w+3)*τ*(density f n + κ/2) ≤ ε^2*f by
    rw [hg.mixed_eq]
    exact h.margin)
  exact mul_le_mul_of_nonneg_left (min_le_left _ _)
    (mul_nonneg (mul_nonneg (by norm_num) (charge_nonneg hg.toRoom ..)) ht)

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
  exact gauge (l:=1) hu hb (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    (by decide) (by decide) (j:=originRate b u) (by simp)

end Scalar7109.Layers
end
end
end AgMerge_Scalar021

section AgMerge_Scalar022
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71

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

variable {s κ ε τ f σ : ℚ} {l : ℕ} {P : ℕ → MvPolynomial Coord E → Prop}
  [Infinite E]

theorem Gate.deny (h : Gate a w b u r t z n m s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m)
    (hg : Gauge B b u l s)
    (ht : Tested B H b u l S y e f κ)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0) : False := by
  subst n
  have h₀ : 0 < strength B l b u := hg.volume_eq.symm ▸ h.pos
  have h₁ := hh.account ht hp hS hD (h.fit hg hτ he) h₀
  have h₂ := h.valid S e hS' (fun x hx =>
    ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
      have hd := ht.model.degree
      rw [hg.first,one_weight] at hd
      exact hd.le) hm)⟩) ht.budget
  simp only [sheets,center,hg.volume_eq,hg.mixed_eq] at h₁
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
        B.Scene H S y e (f/(l:ℚ)^2) (117300/(l:ℚ))) : False := by
  obtain ⟨B,l,m,s,κ,ε,τ,hm,hε,hτ,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc (hg.band hH hi) e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hg ht hS hn hS' hD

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

variable {k : Type} [Field k] [Algebra (Polynomial k) E]
  [CharP E 2130706433] {σ : ℚ}

def brief (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a j : ℕ) (F : MvPolynomial Coord E) :=
  F.totalDegree ≤ a ∧ ShortEq k F ∧ ∀ x ∈ T,F ∈ thick (y x) j

def aux (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a : ℕ) (H : MvPolynomial Coord E) :=
  ∃ F,F ∉ Ideal.span {H} ∧ F.totalDegree ≤ a ∧ ShortEq k F ∧ ∀ x ∈ T,eval (y x) F = 0

theorem brief.lower (h : brief k T y a (j+1) F) : brief k T y a j F :=
  ⟨h.1,h.2.1,fun x hx => thick_anti _ (Nat.le_succ j) (h.2.2 _ hx)⟩

theorem brief.diff (h : brief k T y a (j+1) F) : brief k T y a j (pderiv 3 F) := by
  refine ⟨?_,short_partial h.2.1,fun x hx => partial_thick 3 (h.2.2 x hx)⟩
  exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))

theorem brief.extract (h : brief k T y a (j+1) F) (hh : Prime H)
    (hd : pderiv 3 H ≠ 0) (hj : j < 2130706433) (hf : ¬H^(j+1) ∣ F) :
    aux k T y a H := by
  induction j generalizing F with
  | zero =>
    rw [zero_add,pow_one] at hf
    refine ⟨F,fun he => hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,fun x hx => ?_⟩
    rw [←aeval_eq_eval,←thick_one]
    exact h.2.2 x hx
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
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := h
  exact ⟨F,hF,h₁,h₂,fun x hx => h₃ x (hS hx)⟩

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109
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
open Aster71.Census
open Scalar7109.Census
open MvPolynomial
variable {b₀ u₀ : ℕ} {w₀ : K → ℕ} {a₀ : ℚ}
  [CharP E 2130706433]

def projectedCost (b u : ℚ) (s v : ℕ) :=
  (stripFee s v:ℚ)*((2*b-u)*(v:ℚ)^2+2*u*v*(2*(s:ℚ)-v))/4

theorem TypeCap.lower_count
    (hc : TypeCap R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n) (h₀ : ShortEq k R)
    (ht : T.Nonempty) (he : ∀ z ∈ T,eval (j₀ z) R = 0)
    (hu : 0 < u₀) (h3 : 3 ∉ R.vars)
    (hb : b₀ ≤ y) (hdeg : y ≤ 229) (hs : 2*(y-1) ≤ s)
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
  have hl := (hc.model hR).narrowIndex hj hr hd h₀ hi ha h₃ ht he hsp (by omega) (by omega) (by omega)
  refine hl.trans ?_
  change ((stripFee s v₀:ℚ)/(6:ℚ)^2) * mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 3 ≤ _
  unfold mixed projectedCost
  push_cast
  have hb' : (b₀:ℚ) ≤ y := by exact_mod_cast hb
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ))) (Nat.cast_nonneg (stripFee s v₀) : (0:ℚ) ≤ _)]

end Census
end Scalar7109
end
end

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

def longSum : ℚ := 114354394662104863223534797/47282
def shortSum : ℚ := 42430793418922533329/47282

structure Setup (f : Family) (y : K → Coord → E) where
  basis : f.Basis
  rate : Rate
  rates : rate.Valid basis.d
  ι : K →+* E
  base : E
  d : Derivation ℤ E E
  jets : JetData f ι base d y f.labels 3 2130706433
  supply : Supply f.labels y 148213 63000 148213 (fun _ _ => True) longSum

structure Concrete (k : Type) [Field k] [Algebra (Polynomial k) E]
    (f : Family) (y : K → Coord → E) extends Setup f y where
  scalar_degree : ∀ {z}, z ∈ f.labels → (f.g z).natDegree ≤ 131071
  base_eq : base = algebraMap (Polynomial k) E Polynomial.X
  properties : PhysicalBase k d ι 2130706433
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
  small : b ≤ 229

theorem Concrete.jets_at (g : Concrete k f y) (hS : S ⊆ f.labels) :
    JetData f g.ι (ν Polynomial.X) g.d y S 3 2130706433 := by
  rw [←g.base_eq]
  exact g.jets.sub hS le_rfl

theorem Incidence.projected (h : Incidence f y H b u T) (g : Concrete k f y)
    (hpoly : PolyBox k q H) (hq : q ≤ 1100000000)
    (hu : 0 < u) (h₀ : 3 ∉ H.vars) (hb : b ≤ m) (hm : m ≤ 229)
    (hw : 2*u-1 < 2*(m-1)) :
    (T.card:ℚ) ≤ projectedCost m u (↑(2*(m-1):ℕ)) (↑(2*u-1:ℕ)) :=
  Scalar7109.Census.TypeCap.lower_count h.toTypeCap (g.jets_at h.inside) g.rates g.properties
    (hpoly.short hq (h.degree.le.trans (hb.trans hm)))
    h.nonempty h.vanishes hu h₀ hb hm le_rfl le_rfl hw

namespace Full
variable (h : Full f y H b u T)
include h

theorem low : 3 ≤ u := h.mem_index h.active

theorem derivative : pderiv 3 H ≠ 0 :=
  active_partial (h.degree.le.trans_lt (h.small.trans_lt (by decide : 229 < 2130706433))) h.active

theorem unit (g : Setup f y) (hg : Gauge B b u l s) :
    B.Scene H T y (fun _ => 1) (117300^2/(l:ℚ)^2) (117300/(l:ℚ)) :=
  (hg.band h.toTypeCap h.active).unit g.rates (by decide)
    (g.jets.sub h.inside le_rfl) h.vanishes h.nonempty

end Full
end Scalar7109.Layers
end
end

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

def slice (b u a w : ℕ) : ℚ :=
  (117300^2/720)*costM b u (originRate b u) a w

def discard (b u : ℕ) : ℚ := slice b u b u

theorem Gauge.convert (h : Gauge B b u l (originRate b u)) (a w : ℕ) :
    (117300^2/(l:ℚ)^2)*mixed B.a B.b b u a w = slice b u a w := by
  rw [slice,←h.mixed_eq,←renormalize h.speed.pos]
  ring

namespace Full
variable (h : Full f y H b u T)
include h

theorem singular (g : Setup f y) :
    ((T.filter (fun z => eval (y z) (pderiv 3 H) = 0)).card:ℚ) ≤ discard b u := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  exact ((h.model hg.toRoom).derivative_bound (h.unit g hg) h.derivative).trans_eq
    (Gauge.convert hg ..)

theorem intersection (g : Setup f y) (hG : G ∈ flat.frame E a w) (hn : ¬H ∣ G)
    (hh : ∀ z ∈ T,eval (y z) G = 0) :
    (T.card:ℚ) ≤ slice b u a w := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [←cap_eq hg.toStandard] at hG
  have he := (h.model hg.toRoom).portion_bound (h.unit g hg)
    (fun h' => hn (Ideal.mem_span_singleton.mp h')) hG
  rw [filter_true_of_mem hh,Gauge.convert hg] at he
  exact he

theorem prior (g : Setup f y)
    (hh : slice b u a w < ((z:ℚ)+1)*((T.card:ℚ)-discard b u)) :
    Prior H f.labels y a w b u z := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  apply Prior.of_model (h.model hg.toRoom) (h.unit g hg) h.derivative h.inside
  rw [Gauge.convert hg,Gauge.convert hg]
  exact hh

theorem graph_count (g : Concrete k f y) (hF : ShortEq k H) (hu : u = v+2)
    (hs : m ≤ 17) (hv : 0 < v) (hv' : v ≤ 3) (hy : b ≤ m+1) (hw : v ≤ m)
    (h₁ : firstCost m v ≤ A)
    (h₂ : pderiv 2 (pderiv 3 H) ≠ 0 → 3 ≤ v → secondCost m v ≤ A) :
    (T.card:ℚ) ≤ 517800000000000*A + discard b u := by
  subst u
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
  have hq : Aster71.Law H 3 b (v+2) := ⟨law.ordinary,law.index,law.upper⟩
  have small : Aster71.ListShortEq k H := by
    obtain ⟨P,N,c,⟨hh,hm⟩,hl,he⟩ := hF
    refine ⟨P,N,c,⟨?_,hm⟩,hl,he⟩
    intro u hu
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 131076 ≤ 132042)) _).trans (hh u hu)
  obtain ⟨G,heq,hb⟩ := Aster71.graph_decomp hq hv hv' hw hy
  let p := fun z => eval (y z) (pderiv 3 G.law) = 0
  have hh : ∀ z ∈ T.filter (fun z => ¬p z),eval (y z) G.law = 0 :=
    fun z hz => heq.symm ▸ h.vanishes z (mem_filter.mp hz).1
  have ha : ∀ z ∈ T.filter (fun z => ¬p z),eval (y z) G.A ≠ 0 := by
    intro z hz
    rw [←G.pd_law]
    exact (mem_filter.mp hz).2
  rw [←heq] at h₂ small
  have hh' : G.a ≠ 0 → 3 ≤ v → Aster71.Census.secondCost m v ≤ A := by
    rw [G.pd_law] at h₂
    exact h₂
  have bound := Aster71.Graph.regular_count_list hp (hj.sub (filter_subset _ _) le_rfl)
    hr hb (hs.trans (by decide)) (by omega) hh ha small h₁ hh'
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

def Plain (b u r t z n : ℕ) :=
  Licensed 148213 63000 b u r t z n (117300^2) longSum

def Afford (b u r t z n : ℕ) :=
  Plain b u r t z n ∨
    ((occupancy 7619 3284 b u r t z 7619:ℚ) < shortSum ∧
      Licensed 148213 63000 b u r t z n 7660000000 longSum)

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

theorem plain (g : Setup f y) (hp : Prior D f.labels y 148213 63000 r t z)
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

theorem afford (g : Concrete k f y) (hp : Prior D f.labels y 148213 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (he : Afford b u r t z n) :
    T.card < n := by
  rcases he with he|⟨hs₀,he⟩
  · exact h.plain g.toSetup hp hd ha h₀ he
  have hx := Supply.auxiliary g.supply' (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  refine hb.scene g.rates (by decide) hj ho hw (by positivity) ?_
  -- The geometry gives a stronger cap. Use the value for which the
  -- two sides of the scalar window were certified simultaneously.
  refine (hb.solid g.rates g.properties hj hR hm (by
      obtain ⟨F,hF,hdeg,hsf,hv⟩ := hx.subset (hS.trans h.inside)
      exact ⟨F,hF,hdeg.trans (by decide),hsf,hv⟩)).mono ?_
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

end Full
end Scalar7109.Layers
end
end
end AgMerge_Scalar022

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71

section

noncomputable section
namespace Scalar7109.Factors
open Aster71.Factors
open Aster71.Census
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

end Scalar7109.Factors
end
end

section

noncomputable section
namespace Scalar7109.Factors
open Aster71.Factors
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Aster71.Layers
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

end Scalar7109.Factors
end
end

section

noncomputable section
namespace Scalar7109.Factors
open Aster71.Factors
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Aster71.Layers hiding Supply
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

def long_lift (L : Type) [Field L] [Algebra E L] {σ : ℚ} (h : Scalar7109.Layers.Supply T y b w n (fun _ _ => True) σ) :
    Scalar7109.Layers.Supply T (extended L y) b w n (fun _ _ => True) σ where
  spaces j := liftSpace L (h.spaces j)
  proper j hj := lift_stage (h.proper j hj)
  rows _ _ := fun F _ => Submodule.subset_span (show True from trivial)
  lower := h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj =>
    lift_rank L (h.proper j (mem_range.mp hj))))

theorem setup_lift (L : Type) [Field L] [Algebra E L] [IsGalois E L] (g : Setup f y) :
    Nonempty (Setup f (extended L y)) := by
  obtain ⟨D,hD⟩ := extend_jets L g.jets
  exact ⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩

end Scalar7109.Factors
end
end

section

noncomputable section
namespace Scalar7109.Factors
open Aster71.Factors
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Aster71.Layers hiding Supply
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

end Scalar7109.Factors
end
end

section

noncomputable section
namespace Scalar7109.Factors
open Aster71.Factors
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Aster71.Layers hiding Supply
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

end Scalar7109.Factors
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers hiding Supply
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

open Aster71.Factors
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

def price (W : Trial) (u : ℕ) := W.c*u*100000000000
def limit (W : Trial) (u : ℕ) := W.limits[u-3]?.getD 0
def width (W : Trial) := 92-W.r

def Conditions (W : Trial) (b u : ℕ) :=
  3 ≤ u ∧ u ≤ 3*b ∧ b+W.r ≤ 92 ∧ u+W.t ≤ 38

structure Checked (W : Trial) : Prop where
  rate : 0 < W.c
  project : ∀ u : ℕ,0 < u → u+W.t ≤ 38 →
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u
  localPrice : ∀ b u, W.Conditions b u → W.limit u < b →
    Afford b u W.r W.t W.z (W.price u)
  foreign : ∀ b u,3 ≤ u → u ≤ 3*b → 2*b+W.r ≤ 92 → 2*u+W.t ≤ 38 →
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
    (hb : b+W.r ≤ 92) (hw : u+W.t ≤ 38) (hx : W.price u ≤ T.card) :
    Full f y H b u T := by
  refine ⟨hh,?_,by omega⟩
  by_contra hn
  obtain ⟨h₁,h₂⟩ := h.project u hu hw
  exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn
    (show b ≤ W.width by unfold width;omega) (by unfold width;omega) h₁))

end Trial
end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Aster71.Layers hiding Supply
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

open Aster71.Factors
open Factors
namespace Trial.Checked
variable {W : Trial}
  {L : Type} [Field L] [Algebra E L] [IsGalois E L] [IsSepClosed L]
  [CharP L 2130706433] [Infinite L]

local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

theorem descent (h : W.Checked) (g : Setup f y) (hh : Full f y H b u T)
    (hp : Prior D f.labels y 148213 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hb : b+W.r ≤ 92) (hw : u+W.t ≤ 38) (hx : W.price u ≤ T.card) :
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
    (hp : Prior D f.labels y 148213 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hu : 0 < u) (hb : b+W.r ≤ 92) (hw : u+W.t ≤ 38)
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
end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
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

end Scalar7109.Raw
end
end
