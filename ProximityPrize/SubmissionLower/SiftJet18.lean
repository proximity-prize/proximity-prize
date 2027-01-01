import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.AffineLinear
import Mathlib.Algebra.Polynomial.Expand
import ProximityPrize.SubmissionLower.JetFacet
import Mathlib.Algebra.Polynomial.OfFn
set_option autoImplicit false
section
/-! A dimension bound for three independent directions on a hypersurface. -/
set_option linter.all false
set_option Elab.async false

noncomputable section
namespace Aster71.Plane
open Deck Finset Module MvPolynomial Koala73.Geometry
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

local notation "Coord" => Fin 4

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
  {x y z : Φ} {m t l : ℕ} {v : Fin l → Φ}

private def na5F (a : ℕ) := Contact.entries a (3*a) a

private theorem nby9 {a : ℕ} {e : Contact.Shape} :
    e ∈ na5F a ↔ e.degree ≤ a := by
  rw [na5F,Contact.entry,Contact.ord_eq,Contact.deg_eq]
  omega

private theorem neo8 (E : Type) [Field E] (a : ℕ) :
    finrank E (restrictTotalDegree Coord E a) = (na5F a).card := by
  have he : restrictTotalDegree Coord E a =
      restrictSupport E (↑(na5F a) : Set Contact.Shape) := by
    unfold restrictTotalDegree
    congr 1
    ext e
    exact nby9.symm
  rw [he,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

/-- In a layer of fixed total degree the first three exponents determine the last. -/
private theorem nBA3 (a b : ℕ) :
    (na5F (a+b)).card ≤ b*(a+b+1)^3 + (na5F a).card := by
  have hs : na5F a ⊆ na5F (a+b) := fun _ he =>
    nby9.mpr ((nby9.mp he).trans (Nat.le_add_right ..))
  rw [←card_sdiff_add_card_eq_card hs]
  refine Nat.add_le_add_right ?_ _
  let T := na5F (a+b) \ na5F a
  have hT (e : T) : a < e.val.degree ∧ e.val.degree ≤ a+b := by
    have he := mem_sdiff.mp e.property
    exact ⟨lt_of_not_ge (fun h => he.2 (nby9.mpr h)),nby9.mp he.1⟩
  let code (e : T) : Fin b × Fin (a+b+1) × Fin (a+b+1) × Fin (a+b+1) :=
    ⟨⟨e.val.degree-(a+1),by have := hT e;omega⟩,
     ⟨e.val 0,by have := (hT e).2;rw [Contact.deg_eq] at this;omega⟩,
     ⟨e.val 1,by have := (hT e).2;rw [Contact.deg_eq] at this;omega⟩,
     ⟨e.val 2,by have := (hT e).2;rw [Contact.deg_eq] at this;omega⟩⟩
  have hinj : Function.Injective code := by
    intro e f hef
    have he := hT e
    have hf := hT f
    simp only [code,Prod.mk.injEq,Fin.mk.injEq] at hef
    rw [Contact.deg_eq] at he hf
    simp only [Contact.deg_eq] at hef
    apply Subtype.ext
    ext i
    fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> omega
  have h := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at h
  convert h using 1
  ring

/-- Multiplication by the equation identifies the kernel in the truncated space. -/
private theorem nBA2 (hp : Banner.principal φ H) (hh : H ≠ 0) (a : ℕ) :
    finrank E ((restrictTotalDegree Coord E (a+H.totalDegree)).map φ.toLinearMap) ≤
      H.totalDegree*(a+H.totalDegree+1)^3 := by
  have hk : restrictTotalDegree Coord E (a+H.totalDegree) ⊓ LinearMap.ker φ.toLinearMap =
      (restrictTotalDegree Coord E a).map (LinearMap.mulLeft E H) := by
    ext F
    rw [Submodule.mem_inf,LinearMap.mem_ker,mem_restrictTotalDegree]
    change F.totalDegree ≤ a+H.totalDegree ∧ φ F = 0 ↔ _
    rw [hp F]
    constructor
    · rintro ⟨hF,G,rfl⟩
      refine ⟨G,?_,rfl⟩
      by_cases hG : G = 0
      · rw [hG];exact zero_mem _
      rw [totalDegree_mul_of_isDomain hh hG] at hF
      apply (mem_restrictTotalDegree Coord a G).mpr
      omega
    rintro ⟨G,hG,rfl⟩
    have hg := (mem_restrictTotalDegree Coord a G).mp hG
    exact ⟨(totalDegree_mul H G).trans (by omega),dvd_mul_right _ G⟩
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ h => mul_left_cancel₀ hh h
  have hg := (φ.toLinearMap.domRestrict
    (restrictTotalDegree Coord E (a+H.totalDegree))).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,hk,Banner.inj_map_dim _ hx,
    neo8,neo8] at hg
  exact Nat.le_of_add_le_add_right (hg.trans_le (nBA3 a H.totalDegree))

private theorem nBt6 {J : Type} [Fintype J] {u : J → Φ} {a : ℕ}
    (hp : Banner.principal φ H) (hh : H ≠ 0) (hi : LinearIndependent E u)
    (hu : ∀ j,u j ∈ sheet φ (fun _ => 1) (fun _ => 1) a a) :
    Fintype.card J ≤ H.totalDegree*(a+H.totalDegree+1)^3 := by
  have hs : Submodule.span E (Set.range u) ≤
      (restrictTotalDegree Coord E (a+H.totalDegree)).map φ.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    obtain ⟨P,hP,_,he⟩ := hu j
    exact ⟨P,(mem_restrictTotalDegree _ _ _).mpr
      ((total_of_cap hP).trans (Nat.le_add_right ..)),he⟩
  have ht := (Submodule.finrank_mono hs).trans (nBA2 hp hh a)
  rw [finrank_span_eq_card hi] at ht
  exact ht

/-- The four families have a common denominator at each scale. Take the scale large
enough to absorb the fixed costs into one more block of degree `n*t`. -/
theorem nEB9 (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H) ≠ 0) (hm : 0 < m) (ht : 0 < t)
    (hx : Ribbon φ (fun _ => 1) x m t)
    (hy : Ribbon φ (fun _ => 1) y m t)
    (hz : Ribbon φ (fun _ => 1) z 1 1)
    (hi : ∀ r s : ℕ, LinearIndependent E
      (fun i : Fin l × Fin r × Fin r × Fin s =>
        v i.1 * x^i.2.1.val * y^i.2.2.1.val * z^i.2.2.2.val)) :
    l*m*m ≤ 100*H.totalDegree*t*t := by
  have hh : H ≠ 0 := by
    intro he
    rw [he,map_zero,map_zero] at hn
    exact hn rfl
  obtain ⟨a,d,hd,_,hv⟩ := clears (w₁:=fun _ => 1) (w₂:=fun _ => 1) hφ
    (S:=Submodule.span E (Set.range v)) (Submodule.fg_span (Set.finite_range _))
  obtain ⟨b,hb⟩ := hx
  obtain ⟨c,hc⟩ := hy
  obtain ⟨e,he⟩ := hz
  let n := a+b+c+e+H.totalDegree+1
  have hn' : 0 < n := Nat.succ_pos _
  obtain ⟨dx,hdx,hx⟩ := hb n
  obtain ⟨dy,hdy,hy⟩ := hc n
  obtain ⟨dz,hdz,hz⟩ := he (n*t)
  simp only [Nat.mul_one] at hz
  let A := a+(n*t+b)+(n*t+c)+(n*t+e)
  have hs := nBt6 (a:=A) hp hh
    (independent_times (hi (n*m) (n*t)) (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hdx) hdy) hdz))
    (fun i => by
      change d*dx*dy*dz*(v i.1*x^i.2.1.val*y^i.2.2.1.val*z^i.2.2.2.val) ∈ _
      rw [mul_mul_mul_comm,mul_mul_mul_comm (d*dx) dy,mul_mul_mul_comm d dx]
      exact combine (combine (combine
        (hv _ (Submodule.subset_span (Set.mem_range_self i.1))) (hx _ i.2.1.isLt.le))
        (hy _ i.2.2.1.isLt.le)) (hz _ i.2.2.2.isLt.le))
  simp only [Fintype.card_prod,Fintype.card_fin] at hs
  have hA : A+H.totalDegree+1 ≤ 4*(n*t) := by
    have hnt := Nat.le_mul_of_pos_right n ht
    unfold A
    have hn'' : a+b+c+e+H.totalDegree+1 = n := rfl
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^3*t by positivity)
  calc
    _ = l*(n*m*(n*m*(n*t))) := by ring
    _ ≤ H.totalDegree*(A+H.totalDegree+1)^3 := hs
    _ ≤ H.totalDegree*(4*(n*t))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA _)
    _ = 64*H.totalDegree*t*t*(n^3*t) := by ring
    _ ≤ _ := by gcongr <;> decide

end Aster71.Plane
end
end
section
/-! A pair of directions fixed by suitable derivations cannot be independent at low cost. -/
set_option linter.all false
set_option Elab.async false

noncomputable section
namespace Aster71.Plane
open Deck Finset Module MvPolynomial Koala73.Geometry
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

local notation "Coord" => Fin 4

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
  {x y z w : Φ} {m t p : ℕ} {Δ : Derivation ℤ Φ Φ}

open AlgebraicIndependent in
private theorem ncP4 {s : Set Φ} :
    z ∉ (matroid E Φ).closure s ↔ Transcendental (IntermediateField.adjoin E s) z := by
  rw [matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,
    Transcendental,IntermediateField.isAlgebraic_adjoin_iff]

/- Exchange first with x, then with y. At least one of the two axes is still free. -/
open AlgebraicIndependent in
private theorem nEA4 (hp : Banner.principal φ H) (hn : φ (pderiv 3 H) ≠ 0)
    (htrans : Transcendental (base φ 2) x) (y : Φ) :
    ∃ i : Coord, i < 2 ∧
      Transcendental (IntermediateField.adjoin E {x,y}) (axis φ (1-i)) := by
  let M := matroid E Φ
  let u := axis φ 0
  let v := axis φ 1
  have hi := independent hp hn
  have hu : u ∉ M.closure ∅ := by
    unfold M
    rw [matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,Algebra.adjoin_empty]
    exact fun h => hi.transcendental 0 (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
  have hv : v ∉ M.closure {u} := by
    have h := hi.transcendental_adjoin (i:=1) (s:={0}) (by decide)
    rw [Set.image_singleton] at h
    unfold M
    rw [matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
    exact h
  have hx : x ∉ M.closure {v,u} := by
    have hs : ({v,u} : Set Φ) ⊆ axis φ '' outside 2 := by
      rw [Set.insert_subset_iff,Set.singleton_subset_iff]
      exact ⟨⟨1,⟨by decide,by decide⟩,rfl⟩,⟨0,⟨by decide,by decide⟩,rfl⟩⟩
    exact fun h => (ncP4.mpr htrans) (M.closure_subset_closure hs h)
  have hux : u ∉ M.closure {x} := by
    intro h
    have ins (q : Φ) : insert q (∅ : Set Φ) = {q} := by ext; simp
    have hxu := Matroid.mem_closure_insert (f:=x) hu (by rw [ins]; exact h)
    rw [ins] at hxu
    exact hx (M.closure_subset_closure (Set.subset_insert v {u}) hxu)
  have hvx : v ∉ M.closure {x,u} := fun h => hx (Matroid.mem_closure_insert hv h)
  rw [Set.pair_comm x y]
  by_cases h : u ∈ M.closure {y,x}
  · have he : M.closure {u,x} = M.closure {y,x} :=
      Matroid.closure_insert_congr ⟨h,hux⟩
    rw [Set.pair_comm u x] at he
    rw [he] at hvx
    exact ⟨0,by decide,ncP4.mp hvx⟩
  exact ⟨1,by decide,ncP4.mp h⟩

private theorem three_powers18 [CharP Φ p]
    (hx : Transcendental E x) (hy : Transcendental (IntermediateField.adjoin E {x}) y)
    (hz : Transcendental (IntermediateField.adjoin E {x,y}) z)
    (hd : Quiet E Δ) (hdx : Δ x = 0) (hdy : Δ y = 0) (hdz : Δ z = 0) (hdw : Δ w ≠ 0)
    (r s : ℕ) : LinearIndependent E (fun i : Fin p × Fin r × Fin r × Fin s =>
      w^i.1.val * x^i.2.1.val * y^i.2.2.1.val * z^i.2.2.2.val) := by
  have hxy : LinearIndependent E (fun i : Fin r × Fin r => x^i.1.val * y^i.2.val) :=
    tensor_reverse (trans_powers hy r) (trans_powers hx r)
      (fun i => pow_mem (IntermediateField.mem_adjoin_simple_self E x) i.val)
  have hxyz : LinearIndependent E (fun i : Fin r × Fin r × Fin s =>
      x^i.1.val * y^i.2.1.val * z^i.2.2.val) := by
    have h := tensor_reverse (trans_powers hz s) hxy (fun i =>
      mul_mem (pow_mem (IntermediateField.mem_adjoin_pair_left E x y) _)
        (pow_mem (IntermediateField.mem_adjoin_pair_right E x y) _))
    exact h.comp (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm.injective
  let L := IntermediateField.adjoin E {x,y,z}
  have hL : Quiet L Δ := by
    refine hd.adjoin ?_
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro _ (rfl|rfl|rfl) <;> assumption
  have hxL : x ∈ L := IntermediateField.subset_adjoin E _ (by simp)
  have hyL : y ∈ L := IntermediateField.subset_adjoin E _ (by simp)
  have hzL : z ∈ L := IntermediateField.subset_adjoin E _ (by simp)
  have hi := tensor (hL.powers (n:=p) hdw le_rfl) hxyz (fun i =>
    mul_mem (mul_mem (pow_mem hxL _) (pow_mem hyL _)) (pow_mem hzL _))
  simpa only [mul_assoc] using hi

theorem algebraic_two18 [CharP Φ 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H) ≠ 0) (hm : 0 < m) (ht : 0 < t)
    (hx : Ribbon φ (fun _ => 1) x m t)
    (hy : Ribbon φ (fun _ => 1) y m t)
    (hcost : 100*H.totalDegree*t*t < 2130706433*m*m)
    (htrans : Transcendental (base φ 2) x)
    (hdel : ∀ i : Coord, i < 2 → ∃ Δ : Derivation ℤ Φ Φ,
      Quiet E Δ ∧ Δ x = 0 ∧ Δ y = 0 ∧ Δ (axis φ i) = 1 ∧ Δ (axis φ (1-i)) = 0) :
    IsAlgebraic (IntermediateField.adjoin E {x}) y := by
  by_contra h
  have tx : Transcendental E x := htrans.restrictScalars (algebraMap E (base φ 2)).injective
  have ty : Transcendental (IntermediateField.adjoin E {x}) y := h
  obtain ⟨i,hi,tz⟩ := nEA4 hp hn htrans y
  obtain ⟨D,hd,hdx,hdy,hdw,hdz⟩ := hdel i hi
  exact hcost.not_ge (nEB9 hp hφ hn hm ht hx hy (ribbon_axis φ (fun _ => 1) (1-i))
    (v:=fun j : Fin 2130706433 => axis φ i ^ j.val)
    (three_powers18 tx ty tz hd hdx hdy hdz (hdw.trans_ne one_ne_zero)))

end Aster71.Plane
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open scoped Classical

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {x z w : Φ} {δ D : Derivation ℤ Φ Φ}

section
open Polynomial
variable {K : IntermediateField E Φ} {u v : Φ}

/-- The two dimensional span used for derivatives of coefficients. -/
private def MobiusSpan (K : IntermediateField E Φ) (x u : Φ) : Prop :=
  ∃ a b : Φ, a ∈ K ∧ b ∈ K ∧ u = a + x*b

private theorem MobiusSpan.add (hu : MobiusSpan K x u) (hv : MobiusSpan K x v) :
    MobiusSpan K x (u+v) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hu
  obtain ⟨c,d,hc,hd,rfl⟩ := hv
  exact ⟨a+c,b+d,add_mem ha hc,add_mem hb hd,by ring⟩

private theorem MobiusSpan.sub (hu : MobiusSpan K x u) (hv : MobiusSpan K x v) :
    MobiusSpan K x (u-v) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hu
  obtain ⟨c,d,hc,hd,rfl⟩ := hv
  exact ⟨a-c,b-d,sub_mem ha hc,sub_mem hb hd,by ring⟩

private theorem MobiusSpan.mul (hu : MobiusSpan K x u) (hv : v ∈ K) :
    MobiusSpan K x (u*v) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hu
  exact ⟨a*v,b*v,mul_mem ha hv,mul_mem hb hv,by ring⟩

private theorem mobius_span_quad (ht : Transcendental K z)
    (hnot : ∀ P Q : Polynomial K, P.natDegree ≤ 2 → Q.natDegree ≤ 2 →
      aeval z Q ≠ 0 → x * aeval z Q ≠ aeval z P)
    {r s t : Φ} (hr : MobiusSpan K x r) (hs : MobiusSpan K x s) (ht' : MobiusSpan K x t)
    (he : r*z^2+s*z+t=0) : r=0 ∧ s=0 ∧ t=0 := by
  let f (a b c : K) := C a * Polynomial.X^2 + C b * Polynomial.X + C c
  have hd (a b c : K) : (f a b c).natDegree ≤ 2 := by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le ..).trans ?_) ((natDegree_C_mul_le ..).trans ?_)) ?_ <;> simp
  have hev (a b c : K) : aeval z (f a b c) = (a:Φ)*z^2+(b:Φ)*z+(c:Φ) := by
    simp only [f,map_add,map_mul,map_pow,aeval_C,aeval_X]
    rfl
  have hzero (a b c : K) (h : aeval z (f a b c) = 0) :
      (a:Φ) = 0 ∧ (b:Φ) = 0 ∧ (c:Φ) = 0 := by
    have hp : f a b c = 0 := transcendental_iff_injective.mp ht (by rw [h,map_zero])
    have h₂ : a=0 := by simpa [f,coeff_C_mul,coeff_X_pow] using congrArg (fun p : Polynomial K => p.coeff 2) hp
    have h₁ : b=0 := by simpa [f,coeff_C_mul,coeff_X_pow] using congrArg (fun p : Polynomial K => p.coeff 1) hp
    have h₀ : c=0 := by simpa [f,coeff_C_mul,coeff_X_pow] using congrArg (fun p : Polynomial K => p.coeff 0) hp
    exact ⟨congrArg Subtype.val h₂,congrArg Subtype.val h₁,congrArg Subtype.val h₀⟩
  obtain ⟨a,d,ha,hd',rfl⟩ := hr
  obtain ⟨b,e,hb,he',rfl⟩ := hs
  obtain ⟨c,g,hc,hg,rfl⟩ := ht'
  let P := f ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  let Q := f ⟨d,hd'⟩ ⟨e,he'⟩ ⟨g,hg⟩
  have hi : aeval z P + x * aeval z Q = 0 := by
    simp only [P,Q,hev]
    linear_combination he
  have hQ : aeval z Q = 0 := by
    by_contra h
    exact hnot (-P) Q (by rw [natDegree_neg];exact hd ..) (hd ..) h
      (by rw [map_neg];exact eq_neg_of_add_eq_zero_right hi)
  rw [hQ,mul_zero,add_zero] at hi
  obtain ⟨h₀,h₁,h₂⟩ := hzero _ _ _ hi
  obtain ⟨h₃,h₄,h₅⟩ := hzero _ _ _ hQ
  dsimp only at h₀ h₁ h₂ h₃ h₄ h₅
  simp only [h₀,h₁,h₂,h₃,h₄,h₅,mul_zero,add_zero,and_self]
end

private theorem mobius_span_fixed {K : IntermediateField E Φ}
    (hD : ∀ a ∈ K, MobiusSpan K x (D a))
    (hz : D z = 0) (hw : D w = 0)
    (ht : Transcendental K z) (ht' : Transcendental K w)
    (hx : w ∈ IntermediateField.adjoin K {z}) (hy : z ∈ IntermediateField.adjoin K {w})
    (hnot : ∀ P Q : Polynomial K, P.natDegree ≤ 2 → Q.natDegree ≤ 2 →
      Polynomial.aeval z Q ≠ 0 → x * Polynomial.aeval z Q ≠ Polynomial.aeval z P) :
    ∃ a b c d : Φ, a∈K ∧ b∈K ∧ c∈K ∧ d∈K ∧
      D a=0 ∧ D b=0 ∧ D c=0 ∧ D d=0 ∧ w*(c*z+d)=a*z+b ∧ c*z+d ≠ 0 := by
  obtain ⟨a,b,c,d,he,hn⟩ := mobius ht hx hy
  change w*((c:Φ)*z+(d:Φ)) = (a:Φ)*z+(b:Φ) at he
  change (c:Φ)*z+(d:Φ) ≠ 0 at hn
  by_cases hc : (c:Φ) = 0
  · rw [hc,zero_mul,zero_add] at he hn
    let A := (a:Φ)/(d:Φ)
    let B := (b:Φ)/(d:Φ)
    have hA : A ∈ K := div_mem a.property d.property
    have hB : B ∈ K := div_mem b.property d.property
    have hi : w = A*z+B := by
      unfold A B
      field_simp
      linear_combination he
    have h := congrArg D hi
    simp only [map_add,D.leibniz,hz,hw,smul_zero,zero_add,smul_eq_mul] at h
    have h0 : MobiusSpan K x 0 := ⟨0,0,zero_mem _,zero_mem _,by simp⟩
    obtain ⟨_,hu,hv⟩ := mobius_span_quad ht hnot h0 (hD A hA) (hD B hB)
      (by linear_combination -h)
    exact ⟨A,B,0,1,hA,hB,zero_mem _,one_mem _,hu,hv,map_zero D,D.map_one_eq_zero,
      by simpa only [zero_mul,zero_add,mul_one] using hi,by simp⟩
  let A := (a:Φ)/(c:Φ)
  let B := (b:Φ)/(c:Φ)
  let T := (d:Φ)/(c:Φ)
  have hA : A ∈ K := div_mem a.property c.property
  have hB : B ∈ K := div_mem b.property c.property
  have hT : T ∈ K := div_mem d.property c.property
  have hi : w*(z+T) = A*z+B := by
    unfold A B T
    field_simp
    linear_combination he
  have hne : z+T ≠ 0 := by
    intro h
    apply hn
    unfold T at h
    field_simp at h
    linear_combination h
  have h := congrArg D hi
  simp only [map_add,D.leibniz,hz,hw,smul_zero,zero_add,add_zero,smul_eq_mul] at h
  have ha := hD A hA
  have hb := hD B hB
  have ht₀ := hD T hT
  obtain ⟨hu,hv,_⟩ := mobius_span_quad ht hnot ha (((ha.mul hT).add hb).sub (ht₀.mul hA))
    ((hb.mul hT).sub (ht₀.mul hB)) (by linear_combination D T * hi - (z+T)*h)
  have hwa : w - A ≠ 0 := by
    intro h'
    rw [sub_eq_zero.mp h'] at ht'
    exact ht' (show IsAlgebraic K (algebraMap K Φ ⟨A,hA⟩) from isIntegral_algebraMap.isAlgebraic)
  have h' : (w-A)*D T = 0 := by
    linear_combination h + hv + (z-T) * hu
  have hv := (mul_eq_zero.mp h').resolve_left hwa
  have hb' : D B = 0 := by simpa only [hu,hv,mul_zero,zero_add,add_zero] using h.symm
  exact ⟨A,B,1,T,hA,hB,one_mem _,hT,hu,hb',D.map_one_eq_zero,hv,
    by rwa [one_mul],by rwa [one_mul]⟩

open Deck Gauge Pool MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E}
local notation "K" => Plane.base φ 2

/-- Normalizing by the separant preserves the entire kernel of the derivation. -/
private theorem mobius_has_flow (hd : Follows φ H d₀ δ) (hn : φ (pderiv 3 H) ≠ 0) :
    ∃ D₀, Flow φ d₀ D₀ ∧ ∀ y, δ y = 0 ↔ D₀ y = 0 := by
  let s := φ (pderiv 3 H)
  have he (P : MvPolynomial Coord E) :
      (s⁻¹ • δ) (φ P) = s⁻¹ * φ (Deck.shift d₀ H P) := congrArg (s⁻¹ * ·) (hd P)
  refine ⟨s⁻¹ • δ,⟨?_,?_⟩,?_⟩
  · intro c
    rw [←φ.commutes,←φ.commutes,he,Deck.shift,Implicit.delta]
    change s⁻¹*φ (dr d₀ _ _ (C c))=φ (C (d₀ c))
    rw [dr_C,map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  · intro i hi
    rw [axis,he,Deck.shift,Implicit.delta,dr_X,Implicit.W,ite_eq_right hi.ne,sub_zero,
      after,dite_eq_left hi,map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
    rfl
  intro y
  change δ y = 0 ↔ s⁻¹ * δ y = 0
  rw [mul_eq_zero,or_iff_right (inv_ne_zero hn)]

/-- When the third axis has no quadratic quotient in the invariant generator,
the transition to another invariant generator has invariant coefficients. -/
theorem mobius_fixed (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H) ≠ 0) (hd : Follows φ H d₀ δ)
    (hz : δ z = 0) (hw : δ w = 0)
    (ht : Transcendental K z) (ht' : Transcendental K w)
    (hx : w ∈ IntermediateField.adjoin K {z}) (hy : z ∈ IntermediateField.adjoin K {w})
    (hnot : ∀ P Q : Polynomial K, P.natDegree ≤ 2 → Q.natDegree ≤ 2 →
      Polynomial.aeval z Q ≠ 0 → axis φ 2 * Polynomial.aeval z Q ≠ Polynomial.aeval z P) :
    ∃ a b c d : Φ, a∈K ∧ b∈K ∧ c∈K ∧ d∈K ∧
      δ a=0 ∧ δ b=0 ∧ δ c=0 ∧ δ d=0 ∧ w*(c*z+d)=a*z+b ∧ c*z+d ≠ 0 := by
  obtain ⟨D₀,hf,he⟩ := mobius_has_flow hd hn
  obtain ⟨L,hL,_⟩ := first_partial hp hφ hn
  have hD (a : Φ) (ha : a ∈ K) : MobiusSpan K (axis φ 2) (D₀ a) :=
    ⟨removeAxis φ D₀ L a,L a,hf.removed hL ha,hL.keeps ha,
      by rw [remove_apply,sub_add_cancel]⟩
  obtain ⟨a,b,c,d,ha,hb,hc,hd',h₁,h₂,h₃,h₄,hi,hne⟩ :=
    mobius_span_fixed hD ((he z).mp hz) ((he w).mp hw) ht ht' hx hy hnot
  exact ⟨a,b,c,d,ha,hb,hc,hd',(he a).mpr h₁,(he b).mpr h₂,(he c).mpr h₃,(he d).mpr h₄,hi,hne⟩

end Aster71.Plane
end
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Module
open scoped Classical

local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {z w : Φ} {δ : Derivation ℤ Φ Φ}
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {m t : ℕ}
local notation "K" => Plane.base φ 2

private theorem mobius_partial_agree {i : Coord} {D L : Derivation ℤ Φ Φ}
    (hD : Partial φ i D) (hL : Partial φ i L) {a : Φ} (ha : a ∈ K) : D a = L a := by
  have h : Quiet E (D-L) := by
    intro k
    rw [sub_apply,hD.quiet,hL.quiet,sub_self]
  have h' : Quiet K (D-L) := by
    apply h.adjoin
    rintro _ ⟨j,⟨_,hj⟩,rfl⟩
    rw [sub_apply]
    by_cases he : j = i
    · subst j
      rw [hD.own,hL.own,sub_self]
    rw [hD.rest j ⟨he,hj⟩,hL.rest j ⟨he,hj⟩,sub_self]
  exact sub_eq_zero.mp (h' ⟨a,ha⟩)

/-- Take the first two coordinate derivatives while keeping both invariant generators fixed. -/
theorem nEA6 [CharP Φ 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H) ≠ 0) (hd : Follows φ H d₀ δ)
    (hz : δ z = 0) (hw : δ w = 0)
    (ht : Transcendental K z) (ht' : Transcendental K w)
    (hx : w ∈ IntermediateField.adjoin K {z}) (hy : z ∈ IntermediateField.adjoin K {w})
    (hnot : ∀ P Q : Polynomial K, P.natDegree ≤ 2 → Q.natDegree ≤ 2 →
      Polynomial.aeval z Q ≠ 0 → axis φ 2 * Polynomial.aeval z Q ≠ Polynomial.aeval z P)
    (hv : H.totalDegree < 2130706433) (hr : Ribbon φ (fun _ => 1) z m t)
    (hm : 0 < m) (htot : H.totalDegree*t < 2130706433) :
    ∀ i : Fin 4, i < 2 → ∃ Δ : Derivation ℤ Φ Φ, Quiet E Δ ∧ Δ z=0 ∧ Δ w=0 ∧
      Δ (axis φ i)=1 ∧ Δ (axis φ (if i=0 then 1 else 0))=0 := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd',h₁,h₂,h₃,h₄,he,hne⟩ :=
    mobius_fixed hp hφ hn hd hz hw ht ht' hx hy hnot
  obtain ⟨L,hL⟩ := last_partial hp hφ hn
  have hcut : Cut φ 2 (fun _ => 1) H.totalDegree :=
    make_cut (by decide) (by decide) (by decide) (WeightCap.of_total le_rfl)
      ((hp H).mpr (dvd_refl _)) hn
  have hLz : L z ≠ 0 := fun h =>
    ht (hcut.algebraic hφ hr hm htot hL.base h (hL.own.trans_ne one_ne_zero))
  intro i hi
  let j : Fin 3 := ⟨i.val,by omega⟩
  have hj : j.castSucc = i := rfl
  have hpartial (u : Φ) (hu : u ∈ K) (hu' : δ u = 0) :
      ∃ D, Partial φ i D ∧ D u = 0 := by
    have hv' : IsAlgebraic K u :=
      show IsAlgebraic K (algebraMap K Φ ⟨u,hu⟩) from isIntegral_algebraMap.isAlgebraic
    have h := all_partials hp hφ hn hd hv hv' hu' j
    rwa [hj] at h
  obtain ⟨D,hD,_⟩ := hpartial a ha h₁
  let Δ := D - (D z/L z) • L
  have hΔ (u : Φ) : Δ u = D u - (D z/L z)*L u := rfl
  have hΔz : Δ z = 0 := by rw [hΔ,div_mul_cancel₀ _ hLz,sub_self]
  have hfix (u : Φ) (hu : u ∈ K) (hu' : δ u = 0) : Δ u = 0 := by
    obtain ⟨D',hD',hDu⟩ := hpartial u hu hu'
    have hLu : L u = 0 := hL.base ⟨u,hu⟩
    rw [hΔ,mobius_partial_agree hD hD' hu,hDu,hLu,mul_zero,sub_zero]
  refine ⟨Δ,?_,hΔz,?_,?_,?_⟩
  · intro k
    rw [hΔ,hD.quiet,hL.quiet,mul_zero,sub_zero]
  · have h := congrArg Δ he
    simp only [map_add,Δ.leibniz,hΔz,hfix a ha h₁,hfix b hb h₂,hfix c hc h₃,
      hfix d hd' h₄,smul_zero,zero_add,smul_eq_mul,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hne
  · rw [hΔ,hD.own,hL.rest i ⟨by omega,by omega⟩,mul_zero,sub_zero]
  split <;> rw [hΔ,hD.rest _ ⟨by omega,by omega⟩,hL.rest _ ⟨by omega,by omega⟩,
    mul_zero,sub_zero]

end Aster71.Plane
end
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom Finset
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H P Q : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {δ D : Derivation ℤ Φ Φ}
  {x y z : Φ} {c n m : ℕ} {b : Bool}

namespace Gate18

theorem low_ratio {r : Φ} (hr : r ∈ roofField φ) :
    ∃ P Q : MvPolynomial Coord E, P.degreeOf 3=0 ∧ Q.degreeOf 3=0 ∧ φ Q≠0 ∧ φ P=r*φ Q := by
  obtain ⟨a,b,hab⟩ := (IntermediateField.mem_adjoin_simple_iff (base φ 2) r).mp hr
  have h (f : Polynomial (base φ 2)) : Polynomial.aeval (axis φ 2) f∈floorRing φ := by
    rw [floorRing,Algebra.adjoin_singleton_eq_range_aeval];exact ⟨_,rfl⟩
  by_cases hb : Polynomial.aeval (axis φ 2) b=0
  · exact ⟨0,1,by simp,by simp,by simp,by simp [hab,hb]⟩
  obtain ⟨P,Q,hp,hq,hQ,hu⟩ := chart_floor (h a)
  obtain ⟨R,S,hR,hS,hS',hv⟩ := chart_floor (h b)
  have hR' : φ R ≠ 0 := hv.trans_ne (mul_ne_zero hb hS')
  refine ⟨P*S,R*Q,Graph.last_free (mult_active hp (hS.weaken (by decide))),
    Graph.last_free (mult_active hR (hq.weaken (by decide))),by rw [map_mul];exact mul_ne_zero hR' hQ,?_⟩
  rw [map_mul,map_mul,hu,hv,hab]
  field_simp

theorem no_quad (hp : Banner.principal φ H) (hh : 3 ≤ H.degreeOf 3)
    {r s : Φ} (hr : r ∈ roofField φ) (hs : s ∈ roofField φ) :
    (axis φ 3)^2 ≠ r*axis φ 3+s := by
  intro h
  obtain ⟨P,Q,hp₀,hq₀,hQ,hP⟩ := low_ratio hr
  obtain ⟨R,S,hr₀,hs₀,hS,hR⟩ := low_ratio hs
  let Z₃ : MvPolynomial Coord E := MvPolynomial.X 3
  let L := Z₃^2 * (Q*S)
  let U := (P*S)*Z₃+R*Q
  have hqc : Q ≠ 0 := fun he => hQ (by rw [he,map_zero])
  have hsc : S ≠ 0 := fun he => hS (by rw [he,map_zero])
  have hl : L.degreeOf 3 = 2 := by
    have hZ₃ : Z₃ ≠ 0 := MvPolynomial.X_ne_zero _
    unfold L
    rw [degreeOf_mul_eq (pow_ne_zero 2 hZ₃) (mul_ne_zero hqc hsc),degreeOf_mul_eq hqc hsc,
      hq₀,hs₀,degreeOf_X_self_pow]
  have hu : U.degreeOf 3 ≤ 1 := by
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · have hv := degreeOf_mul_le 3 P S
      have hv' := degreeOf_mul_le 3 (P*S) Z₃
      rw [show Z₃.degreeOf 3=1 from degreeOf_X_self _] at hv'
      omega
    · have := degreeOf_mul_le 3 R Q
      omega
  have hn : L-U ≠ 0 := by
    intro h'
    rw [sub_eq_zero.mp h'] at hl
    omega
  have he : φ (L-U)=0 := by
    simp only [L,U,Z₃,map_sub,map_add,map_mul,map_pow,hP,hR]
    unfold axis at h
    rw [h]
    ring
  obtain ⟨A,hA⟩ := (hp _).mp he
  have := degreeOf_sub_le 3 L U
  rw [hA] at hn this
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at this
  omega

section
variable {K : Type} [Field K] [Algebra K Φ] (L : IntermediateField K Φ)
  {r s a b : Φ}

def pencil (z x : Φ) := ∃ a b : Φ, a∈L ∧ b∈L ∧ x=a*z+b

theorem pencil.inv (hz : z∉L) (hr : r∈L) (hs : s∈L) (h : z^2=r*z+s)
    (hx : pencil L z x) : pencil L z x⁻¹ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  by_cases ha' : a=0
  · subst a; exact ⟨0,b⁻¹,zero_mem _,inv_mem hb,by simp⟩
  have hu : a*z+b ≠ 0 := fun he =>
    hz (show z ∈ L by rw [show z = -b/a from (eq_div_iff ha').mpr
      (by linear_combination he)];exact div_mem (neg_mem hb) ha)
  let B := a*r+b
  have hB : B ∈ L := add_mem (mul_mem ha hr) hb
  have hv : B-a*z≠0 := fun he =>
    hz (show z ∈ L by rw [show z = B/a from (eq_div_iff ha').mpr
      (by linear_combination -he)];exact div_mem hB ha)
  let C := b*B-a^2*s
  have hC : C ∈ L := sub_mem (mul_mem hb hB) (mul_mem (pow_mem ha _) hs)
  have he : (a*z+b)*(B-a*z)=C := by
    unfold C B
    linear_combination -a^2*h
  have hC' : C ≠ 0 := he.symm.trans_ne (mul_ne_zero hu hv)
  refine ⟨-a/C,B/C,div_mem (neg_mem ha) hC,div_mem hB hC,?_⟩
  field_simp
  linear_combination -he

theorem small_tower (hr : r∈L) (hs : s∈L) (h : z^2=r*z+s)
    (hy : y∈IntermediateField.adjoin K {z}) :
    ∃ u v : Φ,u∈L ∧ v∈L ∧ y^2=u*y+v := by
  by_cases hz : z∈L
  · have hy' := (IntermediateField.adjoin_simple_le_iff.mpr hz) hy
    exact ⟨0,y^2,zero_mem _,pow_mem hy' 2,by simp⟩
  have hh : pencil L z y := by
    refine IntermediateField.adjoin_induction (F:=K)
      (motive:=fun a _ => pencil L z a) ?_ ?_ ?_ ?_ ?_ hy
    · rintro a rfl;exact ⟨1,0,one_mem _,zero_mem _,by simp⟩
    · intro a;exact ⟨0,_,zero_mem _,L.algebraMap_mem a,by simp⟩
    · rintro _ _ _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
      exact ⟨a+c,b+d,add_mem ha hc,add_mem hb hd,by ring⟩
    · exact fun _ _ => pencil.inv L hz hr hs h
    · rintro _ _ _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
      exact ⟨a*c*r+a*d+b*c,a*c*s+b*d,add_mem (add_mem (mul_mem (mul_mem ha hc) hr)
        (mul_mem ha hd)) (mul_mem hb hc),add_mem (mul_mem (mul_mem ha hc) hs) (mul_mem hb hd),
        by linear_combination a*c*h⟩
  obtain ⟨a,b,ha,hb,rfl⟩ := hh
  exact ⟨a*r+b+b,a^2*s-b*(a*r+b),add_mem (add_mem (mul_mem ha hr) hb) hb,
    sub_mem (mul_mem (pow_mem ha 2) hs) (mul_mem hb (add_mem (mul_mem ha hr) hb)),
    by linear_combination a^2*h⟩
end

section
local notation "K₂" => base φ 2
local notation "ι" => algebraMap K₂ Φ

theorem axis_large (hp : Banner.principal φ H) (hn : φ (pderiv 3 H) ≠ 0)
    (hh : 3 ≤ H.degreeOf 3) (hy : axis φ 3∈IntermediateField.adjoin K₂ {z}) :
    ∀ P Q : Polynomial K₂, P.natDegree ≤ 2 → Q.natDegree ≤ 2 →
      Polynomial.aeval z Q ≠ 0 → axis φ 2 * Polynomial.aeval z Q ≠ Polynomial.aeval z P := by
  intro P Q hP hQ hd he
  have hx : Transcendental K₂ (axis φ 2) := axis_trans (independent hp hn) 2
  have ha (R : Polynomial K₂) (hh : R.natDegree ≤ 2) :
      Polynomial.aeval z R = ι (R.coeff 0) + ι (R.coeff 1)*z + ι (R.coeff 2)*z^2 := by
    rw [Polynomial.aeval_eq_sum_range' (show R.natDegree < 3 by omega)]
    simp [sum_range_succ,Algebra.smul_def]
  let T (i : ℕ) := axis φ 2*ι (Q.coeff i)-ι (P.coeff i)
  have hv (i : ℕ) : T i ∈ roofField φ :=
    sub_mem (mul_mem (floor_le (floor_axis φ (by decide))) ((roofField φ).algebraMap_mem _))
      ((roofField φ).algebraMap_mem _)
  have hw (i : ℕ) (hT : T i=0) : ι (Q.coeff i)=0 := by
    by_contra hf
    have h : axis φ 2 = ι (P.coeff i / Q.coeff i) := by
      rw [map_div₀]
      exact (eq_div_iff hf).mpr (sub_eq_zero.mp hT)
    exact hx (h.symm ▸ isAlgebraic_algebraMap (x:=P.coeff i / Q.coeff i))
  rw [ha P hP,ha Q hQ] at he
  have hj : T 0 + T 1*z + T 2*z^2=0 := by unfold T; linear_combination he
  by_cases hs : T 2=0
  · by_cases ht : T 1=0
    · have h₀ : T 0=0 := by simpa [hs,ht] using hj
      apply hd
      rw [ha Q hQ,hw 0 h₀,hw 1 ht,hw 2 hs]
      simp
    have hz : z∈roofField φ := by
      rw [show z= -T 0/T 1 from (eq_div_iff ht).mpr
        (by rw [hs] at hj; linear_combination hj)]
      exact div_mem (neg_mem (hv 0)) (hv 1)
    have hu : axis φ 3∈roofField φ := (IntermediateField.adjoin_simple_le_iff.mpr hz) hy
    exact no_quad hp hh (zero_mem _) (pow_mem hu 2) (by simp)
  have hz : z^2 = (-T 1/T 2)*z+(-T 0/T 2) := by
    field_simp
    linear_combination hj
  obtain ⟨r,s,hr,hs,h⟩ := small_tower (roofField φ) (div_mem (neg_mem (hv 1)) (hv 2))
    (div_mem (neg_mem (hv 0)) (hv 2)) hz hy
  exact no_quad hp hh hr hs h
end

end Gate18
end Aster71.Plane
end
end
section
/-! Algebraic elements descend through the two independent rational coordinates. -/
set_option linter.all false
set_option Elab.async false

noncomputable section
namespace Aster71.Plane
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

local notation "Coord" => Fin 4

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
  {x y z : Φ}

open Polynomial in
private theorem nv9N (hz : Transcendental E z)
    (ha : y ∈ IntermediateField.adjoin E {z}) (hy : IsAlgebraic E y) :
    ∃ c : E, y = algebraMap E Φ c := by
  obtain ⟨R,hR⟩ := transfer_rat hz
  obtain ⟨r,s,he⟩ := (IntermediateField.mem_adjoin_simple_iff E y).mp ha
  let f := aeval (RatFunc.X : RatFunc E) r / aeval (RatFunc.X : RatFunc E) s
  have hf : R f = y := by
    rw [he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
  have hg : IsAlgebraic E f := (isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ hy)
  have hc : ∃ c, f = RatFunc.C c := by
    by_contra h
    exact f.transcendental_of_ne_C h hg
  obtain ⟨c,hc⟩ := hc
  refine ⟨c,?_⟩
  rw [←hf,hc]
  exact R.commutes c

private theorem nd71 {s : Set Φ}
    (hz : Transcendental (IntermediateField.adjoin E s) z)
    (hy : IsAlgebraic (IntermediateField.adjoin E s) y)
    (ha : y ∈ IntermediateField.adjoin E (insert z s)) :
    y ∈ IntermediateField.adjoin E s := by
  rw [←Set.singleton_union,Set.union_comm,←IntermediateField.adjoin_adjoin_left] at ha
  obtain ⟨c,hc⟩ := nv9N hz ha hy
  rw [hc]
  exact c.property

open AlgebraicIndependent in
private theorem nbi5 {s : Set Φ} :
    z ∈ (matroid E Φ).closure s ↔ IsAlgebraic (IntermediateField.adjoin E s) z := by
  rw [matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,
    IntermediateField.isAlgebraic_adjoin_iff]

open AlgebraicIndependent MvPolynomial in
/-- Over E(x) the first two axes are still algebraically independent.
Remove them successively from the field containing y. -/
theorem nEB0 (hp : Banner.principal φ H) (hn : φ (pderiv 3 H) ≠ 0)
    (ht : Transcendental (base φ 2) x)
    (ha : y ∈ IntermediateField.adjoin (base φ 2) {x})
    (hy : IsAlgebraic (IntermediateField.adjoin E {x}) y) :
    y ∈ IntermediateField.adjoin E {x} := by
  let M := matroid E Φ
  let u := axis φ 0
  let v := axis φ 1
  have hK : base φ 2 = IntermediateField.adjoin E {v,u} := by
    have he : outside 2 = ({1,0} : Set Coord) := by
      ext i
      change i ≠ 2 ∧ i ≠ 3 ↔ i = 1 ∨ i = 0
      omega
    rw [base,he,Set.image_insert_eq,Set.image_singleton]
  have hi := independent hp hn
  have hu : u ∉ M.closure ∅ := by
    unfold M
    rw [matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,Algebra.adjoin_empty]
    exact fun h => hi.transcendental 0 (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
  have hv : v ∉ M.closure {u} := by
    have h := hi.transcendental_adjoin (i:=1) (s:={0}) (by decide)
    rw [Set.image_singleton] at h
    unfold M
    rw [matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
    exact h
  rw [hK] at ht
  have hx : x ∉ M.closure {v,u} := fun h => ht (nbi5.mp h)
  have hux : u ∉ M.closure {x} := by
    intro h
    have ins (q : Φ) : insert q (∅ : Set Φ) = {q} := by ext; simp
    have hxu := Matroid.mem_closure_insert (f:=x) hu (by rw [ins]; exact h)
    rw [ins] at hxu
    exact hx (M.closure_subset_closure (Set.subset_insert v {u}) hxu)
  have hvx : v ∉ M.closure {x,u} := fun h => hx (Matroid.mem_closure_insert hv h)
  rw [Set.pair_comm x u] at hvx
  have hy' : IsAlgebraic (IntermediateField.adjoin E {u,x}) y :=
    nbi5.mp (M.closure_subset_closure (Set.subset_insert u {x})
      (nbi5.mpr hy))
  change y ∈ (IntermediateField.adjoin (base φ 2) {x}).restrictScalars E at ha
  rw [hK,IntermediateField.adjoin_adjoin_left,Set.insert_union,Set.singleton_union] at ha
  exact nd71 (z:=u) (fun h => hux (nbi5.mpr h)) hy
    (nd71 (z:=v) (fun h => hvx (nbi5.mpr h)) hy' ha)

end Aster71.Plane
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Plane
open Polynomial
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ] {x y : Φ}
local notation "ι" => algebraMap E Φ

private theorem nfh8 (ht : Transcendental E x) (a b c d : E)
    (he : ι a*x^3 + ι b*x^2 + ι c*x + ι d = 0) : a = 0 := by
  let P := C a * Polynomial.X^3 + C b * Polynomial.X^2 + C c * Polynomial.X + C d
  have hp : P = 0 := by
    apply transcendental_iff_injective.mp ht
    simp only [P,map_add,map_mul,map_pow,map_zero,aeval_C,aeval_X]
    exact he
  simpa [P,coeff_C_mul,coeff_X_pow] using congrArg (fun p : Polynomial E => p.coeff 3) hp

/-- If each of y and x+y either generates E(x) or lies in E, then y is affine in x. -/
theorem nfh7 (ht : Transcendental E x)
    (hy : y ∈ IntermediateField.adjoin E {x})
    (hp : x ∈ IntermediateField.adjoin E {y} ∨ ∃ c : E, y = ι c)
    (hq : x ∈ IntermediateField.adjoin E {x+y} ∨ ∃ c : E, x+y = ι c) :
    ∃ a b : E, y = ι a*x + ι b := by
  rcases hp with hp | ⟨c,hc⟩
  case inr => exact ⟨0,c,by rw [map_zero,zero_mul,zero_add,hc]⟩
  rcases hq with hq | ⟨c,hc⟩
  case inr => exact ⟨-1,c,by rw [map_neg,map_one];linear_combination hc⟩
  obtain ⟨a,b,c,d,h₁,hd⟩ := mobius ht hy hp
  obtain ⟨e,f,g,h,h₂,hh⟩ :=
    mobius ht (add_mem (IntermediateField.mem_adjoin_simple_self E x) hy) hq
  -- In the cross product, only the product of both denominators with x contributes to X³.
  have hm : c*g = 0 := by
    refine nfh8 ht (c*g) (c*h+d*g+a*g-e*c)
      (d*h+a*h+b*g-e*d-f*c) (b*h-f*d) ?_
    simp only [map_mul,map_add,map_sub]
    linear_combination (ι c*x+ι d)*h₂ - (ι g*x+ι h)*h₁
  rcases mul_eq_zero.mp hm with hc | hg
  · rw [hc,map_zero,zero_mul,zero_add] at h₁ hd
    refine ⟨a/d,b/d,?_⟩
    rw [map_div₀,map_div₀]
    field_simp
    linear_combination h₁
  rw [hg,map_zero,zero_mul,zero_add] at h₂ hh
  refine ⟨e/h-1,f/h,?_⟩
  rw [map_sub,map_one,map_div₀,map_div₀]
  field_simp
  linear_combination h₂

end Aster71.Plane
end
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom Finset
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H P Q : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {δ D : Derivation ℤ Φ Φ}
  {x y z : Φ} {c n m : ℕ} {b : Bool}

namespace Gate18
open Module
variable {t a k l w : ℕ} {w₁ : Coord → ℕ} {f h : Polynomial Φ}
local notation "K₂" => base φ 2
local notation "ι" => algebraMap E Φ
theorem cloud_member (E : Type) [Field E] [Algebra E Φ] (hh : h≠0) (hf : f∈parts h)
    (hx : x ∈ cloud E f) (n j : ℕ) (hj : j≤n*copies h f) :
    h.leadingCoeff^n*x^j ∈ spread E h^n := by
  unfold Pool.spread
  rw [mul_pow,←prod_pow]
  refine Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _) ?_
  rw [←Finset.prod_erase_mul _ _ hf]
  have he : (1:Φ) ∈ ∏ g∈(parts h).erase f,(cloud E g ^ copies h g)^n := by
    refine product_one fun g hg => ?_
    have hm := monic_cloud E (good hh (mem_of_mem_erase hg)).2.1
    simpa using Submodule.pow_mem_pow _ (Submodule.pow_mem_pow _ hm (copies h g)) n
  have ht : x^j∈ (cloud E f ^ copies h f)^n := by
    rw [←pow_mul,mul_comm (copies h f)]
    exact one_up (monic_cloud E (good hh hf).2.1) hj
      (Submodule.pow_mem_pow _ hx j)
  simpa only [one_mul] using Submodule.mul_mem_mul he ht

theorem ribbon_cloud (hφ : Fractions φ.toRingHom) (hh : h≠0) (hf : f∈parts h)
    (hp : cloud E h≤sheet φ w₁ w₁ t t) (hx : x ∈ cloud E f) :
    Ribbon φ w₁ x (copies h f) t := by
  obtain ⟨y,c,hy,hs⟩ := asymptotic_spread hφ hh hp
  refine ⟨c,fun n => ⟨y*h.leadingCoeff^n,mul_ne_zero hy
    (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hh)),fun j hj => ?_⟩⟩
  rw [mul_assoc]
  exact hs n _ (cloud_member E hh hf hx n j hj)

theorem total_cloud (hφ : Fractions φ.toRingHom) (hh : h≠0) (hf : f∈parts h)
    (hp : h∈Banner.roof φ l a w n) (hx : x ∈ cloud E f) :
    Ribbon φ (fun _ => 1) x (copies h f) a := by
  apply ribbon_cloud hφ hh hf _ hx
  refine cloud_le.mpr fun j => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 j
  have hv : WeightCap (fun _ => 1) a P := by
    intro x hx
    rw [←Finsupp.degree_eq_weight_one]
    exact (Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).1
  exact ⟨P,hv,hv,he⟩

open Polynomial in
private theorem base_simple (hz : Transcendental E z)
    (ha : y ∈ IntermediateField.adjoin E {z}) (hy : IsAlgebraic E y) :
    ∃ c : E, y = algebraMap E Φ c := by
  obtain ⟨R,hR⟩ := transfer_rat hz
  obtain ⟨r,s,he⟩ := (IntermediateField.mem_adjoin_simple_iff E y).mp ha
  let f := aeval (RatFunc.X : RatFunc E) r / aeval (RatFunc.X : RatFunc E) s
  have hf : R f = y := by
    rw [he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
  have hg : IsAlgebraic E f := (isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ hy)
  have hc : ∃ c, f = RatFunc.C c := by
    by_contra h
    exact f.transcendental_of_ne_C h hg
  obtain ⟨c,hc⟩ := hc
  refine ⟨c,?_⟩
  rw [←hf,hc]
  exact R.commutes c

structure Frame (φ : MvPolynomial Coord E →ₐ[E] Φ) (H : MvPolynomial Coord E)
    (d₀ : Derivation ℤ E E) (δ : Derivation ℤ Φ Φ) (m a t : ℕ) : Prop where
  hp : Banner.principal φ H
  hφ : Fractions φ.toRingHom
  hn : φ (pderiv 3 H) ≠ 0
  hd : Follows φ H d₀ δ
  hlarge : 3 ≤ H.degreeOf 3
  hv : H.totalDegree < 2130706433
  ht : H.totalDegree*a < 2130706433
  hm : 0 < m
  ha : 0 < a
  hcost : 100*H.totalDegree*a*a < 2130706433*m*m
  hwidth : Banner.width H*t < 12*m

structure Narrow (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ)
    (m a t : ℕ) (x : Φ) : Prop where
  fixed : δ x = 0
  total : Ribbon φ (fun _ => 1) x m a
  width : Ribbon φ Banner.scale x m t

theorem narrow_of_cloud (hφ : Fractions φ.toRingHom) (hh : h≠0) (hf : f∈parts h)
    (hr : h∈Banner.roof φ l a w (t+1)) (hx : x∈cloud E f) (hz : δ x=0) :
    Narrow φ δ (copies h f) a t x :=
  ⟨hz,total_cloud hφ hh hf hr hx,ribbon_cloud hφ hh hf (last_cap hr) hx⟩

theorem Frame.generates (F : Frame φ H d₀ δ m a t)
    (hx : Narrow φ δ m a t x) (ht : Transcendental K₂ x) (y : Φ) :
    y ∈ IntermediateField.adjoin K₂ {x} := by
  obtain ⟨D,hD,hfix⟩ := has_flow F.hd F.hn
  refine hD.generated F.hφ (hfix _ hx.fixed) ?_ y
  by_contra h
  have hi : LinearIndependent (IntermediateField.adjoin K₂ {x})
      (fun i : Fin 2 => if i=0 then axis φ 2 else 1) := by
    refine linearIndependent_fin2.mpr ?_
    simp only [one_ne_zero,↓reduceIte]
    refine ⟨one_ne_zero,fun r hr => h ?_⟩
    rw [←hr,Algebra.smul_def,mul_one]
    exact r.property
  have hc : Cut φ 2 Banner.scale (Banner.width H) :=
    make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp le_rfl)
      ((F.hp H).mpr (dvd_refl _)) F.hn
  have hw := hc.width_bound F.hφ hx.width (trans_block ht hi)
  change 2*m*(2*3) ≤ _ at hw
  rw [show 2*m*(2*3)=12*m by ring] at hw
  exact F.hwidth.not_ge hw

variable [CharP Φ 2130706433]

theorem Frame.rational (F : Frame φ H d₀ δ m a t)
    (hx : Narrow φ δ m a t x) (ht : Transcendental K₂ x)
    (hy : Narrow φ δ m a t y) :
    y ∈ IntermediateField.adjoin E {x} := by
  apply nEB0 F.hp F.hn ht (F.generates hx ht y)
  by_cases ht' : IsAlgebraic K₂ y
  · exact (constant_of_fixed F.hp F.hφ F.hn F.hd F.hv hy.total F.hm F.ht ht' hy.fixed).tower_top (IntermediateField.adjoin E {x})
  have hg := F.generates hx ht
  have hnot := axis_large F.hp F.hn F.hlarge (hg (axis φ 3))
  have hd := nEA6 F.hp F.hφ F.hn F.hd hx.fixed hy.fixed ht ht'
    (hg y) (F.generates hy ht' x) hnot F.hv hx.total F.hm F.ht
  apply algebraic_two18 F.hp F.hφ F.hn F.hm F.ha hx.total hy.total F.hcost ht
  intro i hi
  have he : 1-i = if i=0 then 1 else 0 := (by decide : ∀ j : Coord, j < 2 → 1-j = if j=0 then 1 else 0) i hi
  rw [he]
  exact hd i hi

theorem Frame.either (F : Frame φ H d₀ δ m a t)
    (hx : Narrow φ δ m a t x) (ht : Transcendental K₂ x)
    (hy : Narrow φ δ m a t y) :
    x ∈ IntermediateField.adjoin E {y} ∨ ∃ c : E, y = ι c := by
  by_cases ht' : IsAlgebraic K₂ y
  · exact Or.inr (base_simple (ht.restrictScalars (algebraMap E K₂).injective)
      (F.rational hx ht hy)
      (constant_of_fixed F.hp F.hφ F.hn F.hd F.hv hy.total F.hm F.ht ht' hy.fixed))
  exact Or.inl (F.rational hy ht' hx)

theorem Frame.line (F : Frame φ H d₀ δ m a t)
    (hx : Narrow φ δ m a t x) (ht : Transcendental K₂ x)
    (hy : Narrow φ δ m a t y) (hs : Narrow φ δ m a t (x+y)) :
    ∃ a b : E, y = ι a*x + ι b :=
  nfh7 (ht.restrictScalars (algebraMap E K₂).injective)
    (F.rational hx ht hy) (F.either hx ht hy) (F.either hx ht hs)

end Gate18
end Aster71.Plane
end
end
section
set_option autoImplicit false
set_option Elab.async false
noncomputable section

namespace Aster71.Plane
open Polynomial

variable {E : Type} [Field E]
local notation "p₁₈" => (2130706433 : ℕ)

/-- Combine the two equations after the substitution T ↦ T^2130706433. -/
def elim18 (σ : E →+* E) (A B : Polynomial E) (a b c d : E) : Polynomial E :=
  expand E p₁₈ (A.map σ) * (C b*A-C a*B) + expand E p₁₈ (B.map σ) * (C d*A-C c*B)

/-- When the second factor has degree below p, each coefficient of its product
with F(T^p) comes from a single pair of terms. -/
private theorem nc5U {p n i : ℕ} (F : Polynomial E) {G : Polynomial E}
    (hg : G.natDegree < p) (hi : i < p) :
    (expand E p F * G).coeff (p*n+i) = F.coeff n * G.coeff i := by
  have hp : 0 < p := (Nat.zero_le i).trans_lt hi
  rw [coeff_mul,Finset.sum_eq_single (p*n,i)]
  · exact congrArg (· * G.coeff i) (coeff_expand_mul' hp F n)
  · rintro ⟨r,s⟩ hmem hne
    have he : r+s = p*n+i := Finset.mem_antidiagonal.mp hmem
    change (expand E p F).coeff r * G.coeff s = 0
    by_cases hs : s < p
    · by_cases hr : p ∣ r
      · obtain ⟨u,rfl⟩ := hr
        have hsi : s = i := by
          have h : (p*u+s)%p = (p*n+i)%p := congrArg (· % p) he
          rwa [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hi] at h
        rw [hsi] at he
        exact (hne (Prod.ext (Nat.add_right_cancel he) hsi)).elim
      rw [coeff_expand hp,ite_eq_right hr,zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (hg.trans_le (le_of_not_gt hs)),mul_zero]
  · exact fun h => (h (Finset.mem_antidiagonal.mpr rfl)).elim

/-- The normalized coefficients force a nonzero eliminant, of bounded degree. -/
theorem nEy4 (σ : E →+* E) {A B : Polynomial E} {a b c d : E} {n : ℕ}
    (hn : n < p₁₈) (hA : A.natDegree ≤ n) (hB : B.natDegree ≤ n)
    (hi : ∃ i, A.coeff i = 1 ∧ B.coeff i = 0)
    (hAn : A.coeff n = 0) (hBn : B.coeff n = 1) (hdet : a*d-b*c ≠ 0) :
    elim18 σ A B a b c d ≠ 0 ∧ (elim18 σ A B a b c d).natDegree ≤ (p₁₈+1)*n := by
  have hdeg (u v : E) : (C u*A-C v*B).natDegree ≤ n :=
    (natDegree_sub_le ..).trans
      (max_le ((natDegree_C_mul_le ..).trans hA) ((natDegree_C_mul_le ..).trans hB))
  constructor
  · intro he
    have hcoeff (j : ℕ) (hj : j < p₁₈) : d*A.coeff j-c*B.coeff j = 0 := by
      have eq := congrArg (fun P : Polynomial E => P.coeff (p₁₈*n+j)) he
      change (elim18 σ A B a b c d).coeff (p₁₈*n+j) = (0 : Polynomial E).coeff (p₁₈*n+j) at eq
      rw [elim18,coeff_add,nc5U _ ((hdeg b a).trans_lt hn) hj,
        nc5U _ ((hdeg d c).trans_lt hn) hj,coeff_map,coeff_map,hAn,hBn,
        map_zero,map_one,zero_mul,zero_add,one_mul,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_zero] at eq
      exact eq
    obtain ⟨i,hAi,hBi⟩ := hi
    have hi' : i < p₁₈ := (le_natDegree_of_ne_zero (hAi.trans_ne one_ne_zero)).trans_lt (hA.trans_lt hn)
    have hd : d = 0 := by simpa only [hAi,hBi,mul_one,mul_zero,sub_zero] using hcoeff i hi'
    have hc : c = 0 := by simpa only [hAn,hBn,mul_zero,mul_one,zero_sub,neg_eq_zero] using hcoeff n hn
    exact hdet (by rw [hc,hd,mul_zero,mul_zero,sub_zero])
  · have hex (F : Polynomial E) (hF : F.natDegree ≤ n) :
        (expand E p₁₈ (F.map σ)).natDegree ≤ p₁₈*n := by
      rw [natDegree_expand,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (natDegree_map_le.trans hF)
    rw [elim18,Nat.add_mul,Nat.one_mul]
    exact natDegree_add_le_of_degree_le
      (natDegree_mul_le_of_le (hex A hA) (hdeg b a))
      (natDegree_mul_le_of_le (hex B hB) (hdeg d c))

theorem nk74 (σ : E →+* E) (A B : Polynomial E) (a b c d zEval19 : E) :
    (elim18 σ A B a b c d).eval zEval19 =
      (A.map σ).eval (zEval19^p₁₈) * (b*A.eval zEval19-a*B.eval zEval19) +
      (B.map σ).eval (zEval19^p₁₈) * (d*A.eval zEval19-c*B.eval zEval19) := by
  simp only [elim18,eval_add,eval_mul,expand_eval,eval_sub,eval_C]

end Aster71.Plane
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Plane
open Gauge Polynomial

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {v : Scale Φ} {μ : ℚ} {f : Polynomial Φ}
  {φ : MvPolynomial (Fin 4) E →ₐ[E] Φ} {u : Fin 4 → E}
local notation "ι" => algebraMap E Φ

/-- Two identities for the eliminant allow the same estimate in either affine chart. -/
private theorem nk75 {a b c d U V P Q x y W : Φ} {s : ℚ}
    (ha : Holds v a 0) (hb : Holds v b 0) (hc : Holds v c 0) (hd : Holds v d 0)
    (hU : Holds v U 0) (hV : Holds v V 0) (hP : Holds v P 0) (hQ : Holds v Q 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : v.val y = v.val x)
    (hm : y*(c*x+d)=a*x+b)
    (hF : Holds v (U*x+V) s) (hG : Holds v (P*y+Q) s)
    (hw : W=P*(b*U-a*V)+Q*(d*U-c*V)) (hn : W ≠ 0) (hv : v.val W = 0) :
    s ≤ min (v.val x) 0 := by
  let r := min (v.val x) 0
  have hxr : Holds v x r := (Holds.self _ _).mono (min_le_left _ _)
  have hyr : Holds v y r := fun _ => hxy.symm ▸ min_le_left _ _
  have hlin {e g : Φ} (he : Holds v e 0) (hg : Holds v g 0) : Holds v (e*x+g) r :=
    ((he.mul hxr).mono (zero_add r).ge).add (hg.mono (min_le_right _ _))
  have hlin' {e g : Φ} (he : Holds v e 0) (hg : Holds v g 0) : Holds v (e*P+g*Q) 0 := by
    simpa only [zero_add] using (he.mul hP).add (hg.mul hQ)
  rcases le_total 0 (v.val x) with h | h
  · have he : W = U*(c*x+d)*(P*y+Q) - (a*P+c*Q)*(U*x+V) := by
      rw [hw]
      linear_combination -U*P*hm
    have hW : Holds v W (r+s) := by
      rw [he]
      apply Holds.sub
      · simpa only [zero_add] using (hU.mul (hlin hc hd)).mul hG
      exact ((hlin' ha hc).mul hF).mono (add_le_add_left (min_le_right _ _) _)
    have ht := hW hn
    rw [hv,show r=0 from min_eq_right h,zero_add] at ht
    rwa [min_eq_right h]
  have he : W*x*y = (b*P+d*Q)*y*(U*x+V) - V*(a*x+b)*(P*y+Q) := by
    rw [hw]
    linear_combination -V*Q*hm
  have hW : Holds v (W*x*y) (r+s) := by
    rw [he]
    simpa only [zero_add] using
      (((hlin' hb hd).mul hyr).mul hF).sub ((hV.mul (hlin ha hb)).mul hG)
  have ht := hW (mul_ne_zero (mul_ne_zero hn hx) hy)
  rw [v.times _ _ (mul_ne_zero hn hx) hy,v.times _ _ hn hx,hv,hxy,zero_add,
    show r = v.val x from min_eq_left h] at ht
  rw [min_eq_left h]
  exact le_of_add_le_add_left ht

/-- A label where the eliminant is nonzero cannot give positive lift. -/
theorem nEy5
    (hv : Gauge.Local v φ.toRingHom u) (σ : E ≃+* E) (θ : Φ ≃+* Φ)
    (hθ : ∀ c : E, θ (ι c) = ι (σ c)) (hs : ∀ x, v.val (θ x) = v.val x)
    («Z» : E) (hz : σ «Z» = «Z»^2130706433) (hμ : 0 < μ) (hmon : f.Monic)
    (A B : Polynomial E) (x : Φ) (hx : x ≠ 0)
    (hf : ∀ i, f.coeff i = ι (A.coeff i)*x + ι (B.coeff i))
    (hi : ∃ i, f.coeff i = x) (a b c d : E)
    (hm : θ x*(ι c*x+ι d) = ι a*x+ι b)
    (hne : (elim18 σ.toRingHom A B a b c d).eval «Z» ≠ 0) :
    Gauge.lift v μ (ι «Z») f ≤ 0 := by
  have hbase : min (v.val x) 0 ≤ score v 0 f := by
    refine le_score hmon.ne_zero fun i => ?_
    rw [zero_mul,sub_zero,hf]
    exact (((hv.constant _).mul (Holds.self v x)).mono (by rw [zero_add];exact min_le_left _ _)).add
      ((hv.constant _).mono (min_le_right _ _))
  have hrep : f = A.map ι * C x + B.map ι := by
    ext i
    rw [coeff_add,coeff_mul_C,coeff_map,coeff_map,hf]
  have heval : f.eval (ι «Z») = ι (A.eval «Z»)*x + ι (B.eval «Z») := by
    rw [hrep,eval_add,eval_mul,eval_C,eval_map_apply,eval_map_apply]
  let s := score v μ (taylor (ι «Z») f)
  have hF : Holds v (ι (A.eval «Z»)*x + ι (B.eval «Z»)) s := by
    have h := v.coeff μ (taylor (ι «Z») f) 0
    rw [taylor_coeff_zero,heval,Nat.cast_zero,mul_zero,sub_zero] at h
    exact h
  have hG : Holds v (ι (σ (A.eval «Z»))*θ x + ι (σ (B.eval «Z»))) s := by
    rw [←hθ,←hθ,←map_mul,←map_add]
    intro h
    rw [hs]
    exact hF ((map_ne_zero_iff _ θ.injective).mp h)
  have hmap (R : Polynomial E) : (R.map σ.toRingHom).eval («Z»^2130706433) = σ (R.eval «Z») := by
    rw [← show σ.toRingHom «Z» = «Z»^2130706433 from hz,eval_map_apply]
    rfl
  let W := (elim18 σ.toRingHom A B a b c d).eval «Z»
  have hw : ι W =
      ι (σ (A.eval «Z»))*(ι b*ι (A.eval «Z»)-ι a*ι (B.eval «Z»)) +
      ι (σ (B.eval «Z»))*(ι d*ι (A.eval «Z»)-ι c*ι (B.eval «Z»)) := by
    simp only [W,nk74,hmap,map_add,map_mul,map_sub]
  have hbound : s ≤ min (v.val x) 0 :=
    nk75 (hv.constant a) (hv.constant b) (hv.constant c) (hv.constant d)
      (hv.constant _) (hv.constant _) (hv.constant _) (hv.constant _) hx
      ((map_ne_zero_iff _ θ.injective).mpr hx) (hs x) hm hF hG hw
      ((map_ne_zero_iff _ (ι).injective).mpr hne) (hv.scalar hne)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound.trans hbase)) hμ.le

end Aster71.Plane
end
end
end
section
/-! Transport a differential equation through a coefficient automorphism preserving its law. -/
set_option linter.all false
set_option Elab.async false

noncomputable section
namespace Aster71.Plane
open MvPolynomial
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

/-- Two fraction presentations with the same kernel give a field isomorphism. -/
private theorem nl6a {R F : Type} [CommRing R] [Field F]
    {f g : R →+* F} (hf : Fractions f) (hg : Fractions g)
    (hk : ∀ a, f a = 0 ↔ g a = 0) :
    ∃ θ : F ≃+* F, ∀ a, θ (f a) = g a := by
  choose a b hb ha using hf
  have hb' (x : F) : g (b x) ≠ 0 := fun h => hb x ((hk _).mpr h)
  let T (x : F) := g (a x) / g (b x)
  have eval (x : F) : T x * g (b x) = g (a x) := div_mul_cancel₀ _ (hb' x)
  have spec (x : F) (p q : R) (he : f p = x*f q) : T x * g q = g p := by
    have h₀ : f (p*b x-a x*q) = 0 := by
      rw [map_sub,map_mul,map_mul,he,ha]
      ring
    have h := (hk _).mp h₀
    rw [map_sub,map_mul,map_mul,sub_eq_zero] at h
    apply mul_right_cancel₀ (hb' x)
    rw [h,mul_right_comm (T x),eval]
  have him (p : R) : T (f p) = g p := by
    simpa only [map_one,mul_one] using spec (f p) p 1 (by simp)
  have hprod (x y : F) : g (b x*b y) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (hb' x) (hb' y)
  let t : F →+* F := {
    toFun := T
    map_zero' := by simpa only [map_zero] using him 0
    map_one' := by simpa only [map_one] using him 1
    map_add' := by
      intro x y
      apply mul_right_cancel₀ (hprod x y)
      rw [spec (x+y) (a x*b y+a y*b x) (b x*b y) (by
        simp only [map_add,map_mul,ha];ring)]
      simp only [map_add,map_mul,←eval]
      ring
    map_mul' := by
      intro x y
      apply mul_right_cancel₀ (hprod x y)
      rw [spec (x*y) (a x*a y) (b x*b y) (by
        simp only [map_mul,ha];ring)]
      simp only [map_mul,←eval]
      ring }
  have hsur : Function.Surjective t := by
    intro x
    obtain ⟨p,q,hq,he⟩ := hg x
    refine ⟨f p / f q,?_⟩
    rw [map_div₀]
    change T (f p) / T (f q) = x
    rw [him,him,he,mul_div_cancel_right₀ _ hq]
  exact ⟨RingEquiv.ofBijective t ⟨t.injective,hsur⟩,him⟩

local notation "Coord" => Fin 4

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
  {σ : E ≃+* E} {θ : Φ ≃+* Φ}
  {d₀ : Derivation ℤ E E} {δ : Derivation ℤ Φ Φ}

theorem nh0k (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (σ : E ≃+* E) (hs : Associated (MvPolynomial.map σ.toRingHom H) H) :
    ∃ θ : Φ ≃+* Φ, ∀ P, θ (φ P) = φ (MvPolynomial.map σ.toRingHom P) := by
  let τ := MvPolynomial.mapEquiv Coord σ
  refine nl6a (g:=φ.toRingHom.comp τ.toRingHom) hφ ?_ ?_
  · intro x
    obtain ⟨p,q,hq,he⟩ := hφ x
    refine ⟨τ.symm p,τ.symm q,?_,?_⟩
    · change φ (τ (τ.symm q)) ≠ 0
      rw [τ.apply_symm_apply]
      exact hq
    change φ (τ (τ.symm p)) = x * φ (τ (τ.symm q))
    rw [τ.apply_symm_apply,τ.apply_symm_apply]
    exact he
  intro P
  change φ P = 0 ↔ φ (MvPolynomial.map σ.toRingHom P) = 0
  rw [hp,hp]
  exact (map_dvd_iff (a:=H) (b:=P) τ).symm.trans hs.dvd_iff_dvd_left

private theorem nc5F (hc : ∀ e, d₀ (σ e) = σ (d₀ e)) (P : MvPolynomial Coord E) :
    dr d₀ 1 (after 3) (MvPolynomial.map σ.toRingHom P) =
      MvPolynomial.map σ.toRingHom (dr d₀ 1 (after 3) P) := by
  have ha (i : Coord) :
      MvPolynomial.map σ.toRingHom (after 3 i : MvPolynomial Coord E) = after 3 i := by
    unfold after
    split <;> simp
  have hd : Aster71.shift d₀ (MvPolynomial.map σ.toRingHom P) =
      MvPolynomial.map σ.toRingHom (Aster71.shift d₀ P) := by
    ext i
    rw [shift_coeff,coeff_map,coeff_map,shift_coeff]
    exact hc _
  simp only [dr_apply,map_add,map_mul,map_one,map_sum,pderiv_map,ha,hd]

/-- The unit relating the two equations rescales the derivation.
Leibniz terms involving its derivative vanish on the hypersurface. -/
private theorem nh0m (hp : Banner.principal φ H)
    (hs : Associated (MvPolynomial.map σ.toRingHom H) H)
    (hθ : ∀ P, θ (φ P) = φ (MvPolynomial.map σ.toRingHom P))
    (hd : Deck.Follows φ H d₀ δ) (hc : ∀ e, d₀ (σ e) = σ (d₀ e)) :
    ∃ c : Φ, ∀ P, δ (θ (φ P)) = θ (δ (φ P)) * c := by
  have hh : φ (MvPolynomial.map σ.toRingHom H) = 0 := by
    rw [←hθ,(hp H).mpr (dvd_refl _),map_zero]
  obtain ⟨u,hu⟩ := hs
  let c := φ (u : MvPolynomial Coord E)
  have hscale (D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)) :
      φ (D H) = φ (D (MvPolynomial.map σ.toRingHom H)) * c := by
    conv_lhs => rw [←hu,D.leibniz,smul_eq_mul,smul_eq_mul]
    rw [map_add,map_mul,map_mul,hh,zero_mul,zero_add,mul_comm]
  have hp' := hscale ((pderiv (R:=E) 3).restrictScalars ℤ)
  change φ (pderiv 3 H) = φ (pderiv 3 (MvPolynomial.map σ.toRingHom H)) * c at hp'
  rw [pderiv_map] at hp'
  have hd' := hscale (dr d₀ 1 (after 3))
  rw [nc5F hc] at hd'
  refine ⟨c, fun P => ?_⟩
  rw [hθ,hd,hd,hθ]
  simp only [Deck.shift,Implicit.delta_formula,map_sub,map_mul,nc5F hc,pderiv_map,hp',hd']
  ring

theorem nh0l (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hs : Associated (MvPolynomial.map σ.toRingHom H) H)
    (hθ : ∀ P, θ (φ P) = φ (MvPolynomial.map σ.toRingHom P))
    (hd : Deck.Follows φ H d₀ δ) (hc : ∀ e, d₀ (σ e) = σ (d₀ e)) :
    ∀ z, δ z = 0 → δ (θ z) = 0 := by
  obtain ⟨c,hc'⟩ := nh0m hp hs hθ hd hc
  intro z hz
  obtain ⟨a,b,hb,he⟩ := hφ z
  change φ a = z * φ b at he
  change φ b ≠ 0 at hb
  have hD := congrArg δ he
  rw [δ.leibniz,smul_eq_mul,smul_eq_mul,hz,mul_zero,add_zero] at hD
  have hT := congrArg δ (congrArg θ he)
  rw [map_mul θ,δ.leibniz,smul_eq_mul,smul_eq_mul,hc',hc',hD,map_mul] at hT
  apply mul_left_cancel₀ ((map_ne_zero_iff θ θ.injective).mpr hb)
  rw [mul_zero]
  linear_combination -hT

end Aster71.Plane
end
end
section
/-! A coefficient automorphism fixing a sample preserves its local order. -/
set_option linter.all false
set_option Elab.async false

noncomputable section
namespace Aster71.Plane
open MvPolynomial Koala73.Geometry
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E} {v : Gauge.Scale Φ}
  {σ : E ≃+* E} {θ : Φ ≃+* Φ}

/-- Both ideals defining proximity are invariant. For the sample ideal it suffices
to check ordinary evaluation and then take powers. -/
private theorem nEA7
    (hθ : ∀ P, θ (φ P) = φ (MvPolynomial.map σ.toRingHom P))
    (hu : ∀ i, σ (u i) = u i) (P : MvPolynomial Coord E) (n : ℕ) :
    Near φ.toRingHom u n (MvPolynomial.map σ.toRingHom P) ↔ Near φ.toRingHom u n P := by
  let T := MvPolynomial.map (σ:=Coord) σ.toRingHom
  have hT : Function.Bijective T := (MvPolynomial.mapEquiv Coord σ).bijective
  have hk : Ideal.comap T (RingHom.ker φ.toRingHom) = RingHom.ker φ.toRingHom := by
    ext Q
    rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
    change φ (MvPolynomial.map σ.toRingHom Q) = 0 ↔ φ Q = 0
    rw [←hθ,map_eq_zero_iff θ θ.injective]
  have ht : Ideal.comap T (thick u 1) = thick u 1 := by
    ext Q
    have he := MvPolynomial.map_eval σ.toRingHom u Q
    rw [show σ.toRingHom ∘ u = u from funext hu] at he
    rw [Ideal.mem_comap,thick_one,thick_one,aeval_eq_eval]
    change MvPolynomial.eval u (MvPolynomial.map σ.toRingHom Q) = 0 ↔ _
    rw [←he,map_eq_zero_iff σ.toRingHom σ.injective]
  have hk' := Ideal.map_comap_of_surjective T hT.2 (RingHom.ker φ.toRingHom)
  have ht' := Ideal.map_comap_of_surjective T hT.2 (thick u 1)
  rw [hk] at hk'
  rw [ht] at ht'
  have hn : Ideal.map T (thick u n) = thick u n := by
    rw [thick_eq_pow u n,Ideal.map_pow,ht']
  have he := Ideal.comap_map_of_bijective T hT (I:=RingHom.ker φ.toRingHom ⊔ thick u n)
  rw [Ideal.map_sup,hk',hn] at he
  change P ∈ Ideal.comap T (RingHom.ker φ.toRingHom ⊔ thick u n) ↔ _
  rw [he,Near]

theorem conjugate_val18 (hφ : Fractions φ.toRingHom)
    (hθ : ∀ P, θ (φ P) = φ (MvPolynomial.map σ.toRingHom P))
    (hv : Gauge.Local v φ.toRingHom u) (hu : ∀ i, σ (u i) = u i) :
    ∀ x, v.val (θ x) = v.val x := by
  have hpoly (P : MvPolynomial Coord E) : v.val (θ (φ P)) = v.val (φ P) := by
    by_cases hp : φ P = 0
    · rw [hp,map_zero]
    have hq : φ (MvPolynomial.map σ.toRingHom P) ≠ 0 := by
      rw [←hθ]
      exact (map_ne_zero_iff θ θ.injective).mpr hp
    obtain ⟨m,hm,hm'⟩ := hv.order (P:=P) hp
    obtain ⟨n,hn,hn'⟩ := hv.order (P:=MvPolynomial.map σ.toRingHom P) hq
    rw [hθ]
    exact le_antisymm
      (hn.le.trans (hv.iff_near.mpr ((nEA7 hθ hu P n).mp hn') hp))
      (hm.le.trans (hv.iff_near.mpr ((nEA7 hθ hu P m).mpr hm') hq))
  intro x
  by_cases hx : x = 0
  · rw [hx,map_zero]
  obtain ⟨P,Q,hQ,he⟩ := hφ x
  change φ P = x * φ Q at he
  change φ Q ≠ 0 at hQ
  have hp := hpoly P
  rw [he,map_mul,v.times _ _ ((map_ne_zero_iff θ θ.injective).mpr hx)
    ((map_ne_zero_iff θ θ.injective).mpr hQ),hpoly Q,v.times _ _ hx hQ] at hp
  exact add_right_cancel hp

end Aster71.Plane
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Plane
open Pool Polynomial
open scoped Classical

variable {E Φ : Type} [Field E] [Field Φ] {δ : Derivation ℤ Φ Φ}
  {h f : Polynomial Φ} {k : ℕ}

theorem avoid18_degree (hf : f ∈ parts h) : f.natDegree ≤ h.natDegree :=
  (Nat.le_mul_of_pos_left _ (copies_pos hf)).trans (size_le hf)

/-- One product excludes all bad labels. The multiplicity of each selected
factor pays for at least k+1 times its degree. -/
theorem nf18 (hh : h ≠ 0) (R : Polynomial Φ → E → Prop)
    (hall : ∀ f ∈ parts h, coeffDer δ f = 0 → k < copies h f →
      ∃ W : Polynomial E, W ≠ 0 ∧ W.natDegree ≤ (2130706433+1)*f.natDegree ∧
        ∀ z : E, W.eval z ≠ 0 → R f z) :
    ∃ W : Polynomial E, W ≠ 0 ∧ W.natDegree*(k+1) ≤ (2130706433+1)*h.natDegree ∧
      ∀ z : E, W.eval z ≠ 0 → ∀ f ∈ parts h, coeffDer δ f = 0 → k < copies h f → R f z := by
  have hchoice (f : Polynomial Φ) :
      ∃ W : Polynomial E, W ≠ 0 ∧
        W.natDegree*(k+1) ≤ (2130706433+1)*(copies h f*f.natDegree) ∧
        (f ∈ parts h → coeffDer δ f = 0 → k < copies h f →
          ∀ z : E, W.eval z ≠ 0 → R f z) := by
    by_cases hs : f ∈ parts h ∧ coeffDer δ f = 0 ∧ k < copies h f
    · obtain ⟨hf,hδ,hk⟩ := hs
      obtain ⟨W,hn,hd,hw⟩ := hall f hf hδ hk
      refine ⟨W,hn,?_,fun _ _ _ => hw⟩
      refine (Nat.mul_le_mul_right (k+1) hd).trans ?_
      rw [Nat.mul_assoc,Nat.mul_comm f.natDegree]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
    exact ⟨1,one_ne_zero,by simp,fun hf hδ hk => (hs ⟨hf,hδ,hk⟩).elim⟩
  choose W hn hd hw using hchoice
  refine ⟨∏ f ∈ parts h, W f, Finset.prod_ne_zero_iff.mpr (fun f _ => hn f),?_,?_⟩
  · rw [natDegree_prod _ _ (fun f _ => hn f),Finset.sum_mul,←budget h,Finset.mul_sum]
    exact Finset.sum_le_sum fun f _ => hd f
  intro z hz f hf hδ hk
  rw [eval_prod] at hz
  exact hw f hf hδ hk z (Finset.prod_ne_zero_iff.mp hz f hf)

end Aster71.Plane
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom Finset
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H P Q : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {δ D : Derivation ℤ Φ Φ}
  {x y z : Φ} {c n m : ℕ} {b : Bool}

namespace Gate18
open Module
variable {t a k l w : ℕ} {w₁ : Coord → ℕ} {f h : Polynomial Φ}
local notation "K₂" => base φ 2
local notation "ι" => algebraMap E Φ

variable {σ : E ≃+* E} {θ : Φ ≃+* Φ} {u : Coord → E} {v : Scale Φ} {μ : ℚ}
structure Twist (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ)
    (σ : E ≃+* E) (θ : Φ ≃+* Φ) : Prop where
  mapped : ∀ P, θ (φ P)=φ (MvPolynomial.map σ.toRingHom P)
  fixed : ∀ z, δ z=0 → δ (θ z)=0

theorem Twist.scalar (T : Twist φ δ σ θ) (a : E) : θ (ι a)=ι (σ a) := by
  rw [←φ.commutes]
  change θ (φ (C a))=_
  rw [T.mapped,map_C]
  exact φ.commutes _

theorem Twist.ribbon (T : Twist φ δ σ θ) (hr : Ribbon φ w₁ x m t) :
    Ribbon φ w₁ (θ x) m t := by
  obtain ⟨r,hr⟩ := hr
  refine ⟨r,fun j => ?_⟩
  obtain ⟨d,hd,h⟩ := hr j
  refine ⟨θ d,(map_ne_zero_iff θ θ.injective).mpr hd,fun i hi => ?_⟩
  obtain ⟨P,ha,hb,he⟩ := h i hi
  exact ⟨_,ha.mapped σ.toRingHom,hb.mapped σ.toRingHom,by rw [←T.mapped,he,map_mul,map_pow]⟩

theorem Twist.narrow (T : Twist φ δ σ θ) (hx : Narrow φ δ m a t x) :
    Narrow φ δ m a t (θ x) :=
  ⟨T.fixed _ hx.fixed,T.ribbon hx.total,T.ribbon hx.width⟩

theorem twist_nonconstant (T : Twist φ δ σ θ) (ht : Transcendental E x) (e : E) :
    θ x ≠ ι e := by
  intro he
  have hx : x = ι (σ.symm e) := θ.injective (by rw [T.scalar,σ.apply_symm_apply,he])
  apply ht
  rw [hx]
  exact isIntegral_algebraMap.isAlgebraic

theorem twist_mobius [CharP Φ 2130706433] (F : Frame φ H d₀ δ m a t)
    (T : Twist φ δ σ θ) (hx : Narrow φ δ m a t x) (ht : Transcendental K₂ x) :
    ∃ a b c d : E, θ x*(ι c*x+ι d)=ι a*x+ι b ∧ a*d-b*c≠0 := by
  have ht' := ht.restrictScalars (algebraMap E K₂).injective
  have hc := twist_nonconstant T ht'
  have hy := T.narrow hx
  rcases F.either hx ht hy with hv|⟨e,he⟩
  case inr => exact (hc e he).elim
  obtain ⟨a,b,c,d,he,hne⟩ := mobius ht' (F.rational hx ht hy) hv
  refine ⟨a,b,c,d,he,fun h => ?_⟩
  have he' : ι a*ι d = ι b*ι c := by rw [←map_mul,←map_mul,sub_eq_zero.mp h]
  by_cases hz : c=0
  · subst c
    rw [map_zero,zero_mul,zero_add] at he hne
    rw [map_zero,mul_zero] at he'
    rw [(mul_eq_zero.mp he').resolve_right hne,zero_mul,zero_add] at he
    exact hc (b/d) (by rw [map_div₀,eq_div_iff hne];exact he)
  have hz' := (map_ne_zero_iff ι (algebraMap E Φ).injective).mpr hz
  apply hc (a/c)
  rw [map_div₀,eq_div_iff hz']
  apply mul_right_cancel₀ hne
  linear_combination ι c * he - he'

theorem affine_unique {a b c d : E} (ht : Transcendental E x)
    (h : ι a*x+ι b=ι c*x+ι d) : a=c ∧ b=d := by
  have he : a=c := by
    by_contra hn
    have hh : ι (a-c)≠0 := (map_ne_zero_iff ι (algebraMap E Φ).injective).mpr (sub_ne_zero.mpr hn)
    have hs : x=ι ((d-b)/(a-c)) := by
      rw [map_div₀,eq_div_iff hh,map_sub,map_sub]
      linear_combination h
    apply ht
    rw [hs]
    exact isIntegral_algebraMap.isAlgebraic
  rw [he] at h
  exact ⟨he,(algebraMap E Φ).injective (add_left_cancel h)⟩

theorem affine_coeff18 (ht : Transcendental E x) (hmon : f.Monic)
    (hi : ∃ i, f.coeff i=x) (hf : ∀ i,∃ a b : E, f.coeff i=ι a*x+ι b) :
    ∃ A B : Polynomial E, A.natDegree≤f.natDegree ∧ B.natDegree≤f.natDegree ∧
       (∃ i, A.coeff i=1 ∧ B.coeff i=0) ∧ A.coeff f.natDegree=0 ∧
       B.coeff f.natDegree=1 ∧ ∀ i,f.coeff i=ι (A.coeff i)*x+ι (B.coeff i) := by
  choose a b h using hf
  let n := f.natDegree+1
  let A := Polynomial.ofFn n (fun i => a i)
  let B := Polynomial.ofFn n (fun i => b i)

  have eq (i : ℕ) : f.coeff i=ι (A.coeff i)*x+ι (B.coeff i) := by
    unfold A B
    by_cases hn : i<n
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hn,Polynomial.ofFn_coeff_eq_val_of_lt _ hn]
      exact h i
    rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hn),
      Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hn),map_zero,zero_mul,zero_add]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (le_of_not_gt hn)
  obtain ⟨i,hi⟩ := hi
  have hm := affine_unique (a:=A.coeff f.natDegree) (b:=B.coeff f.natDegree) (c:=0) (d:=1)
    ht (by rw [←eq,map_zero,map_one,zero_mul,zero_add];exact hmon)
  have hn : 1≤n := by unfold n;omega
  refine ⟨A,B,Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt hn _),
    Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt hn _),⟨i,affine_unique ht ?_⟩,hm.1,hm.2,eq⟩
  rw [←eq,hi,map_one,one_mul,map_zero,add_zero]

variable [CharP Φ 2130706433]

def Protect (φ : MvPolynomial Coord E →ₐ[E] Φ) (σ : E ≃+* E)
    (f : Polynomial Φ) (z : E) : Prop :=
  σ z=z^2130706433 → ∀ v : Scale Φ, ∀ u : Coord → E, Gauge.Local v φ.toRingHom u →
    (∀ i, σ (u i)=u i) → ∀ μ : ℚ, 0<μ → f.eval (ι z)≠0 → lift v μ (ι z) f≤0

theorem Twist.protect (T : Twist φ δ σ θ)
    (F : Frame φ H d₀ δ (copies h f) a t) (hh : h≠0)
    (hr : h∈Banner.roof φ l a w (t+1)) (hf : f∈parts h)
    (he : coeffDer δ f=0) (hn : h.natDegree<2130706433) :
    ∃ W : Polynomial E, W ≠ 0 ∧ W.natDegree ≤ (2130706433+1)*f.natDegree ∧
      ∀ z : E, W.eval z ≠ 0 → Protect φ σ f z := by
  have fx (i : ℕ) : δ (f.coeff i) = 0 := by
    rw [←coeffDer_coeff,he,Polynomial.coeff_zero]
  have hx (i : ℕ) : Narrow φ δ (copies h f) a t (f.coeff i) :=
    narrow_of_cloud F.hφ hh hf hr (cloud_coeff E f i) (fx i)

  by_cases hc : ∀ i, IsAlgebraic K₂ (f.coeff i)
  · refine ⟨1,one_ne_zero,by simp,fun z _ _ v u hv _ μ hμ hz => ?_⟩
    exact hv.no_gain isIntegral_algebraMap.isAlgebraic hμ (good hh hf).2.1.ne_zero hz
      (fun i => constant_of_fixed F.hp F.hφ F.hn F.hd F.hv (hx i).total F.hm F.ht (hc i) (fx i))
  obtain ⟨i,hi⟩ := not_forall.mp hc
  have ht : Transcendental K₂ (f.coeff i) := hi
  have ht' := ht.restrictScalars (algebraMap E K₂).injective
  have hmon := (good hh hf).2.1
  obtain ⟨A,B,hA,hB,hAB,hAn,hBn,hff⟩ := affine_coeff18 ht' hmon ⟨i,rfl⟩
    (fun j => F.line (hx i) ht (hx j) (narrow_of_cloud F.hφ hh hf hr
      (add_mem (cloud_coeff E f i) (cloud_coeff E f j)) (by rw [map_add,fx,fx,add_zero])))
  obtain ⟨a,b,c,d,hm,hd⟩ := twist_mobius F T (hx i) ht
  have he := nEy4 σ.toRingHom ((avoid18_degree hf).trans_lt hn) hA hB hAB hAn hBn hd
  refine ⟨_,he.1,he.2,fun z hw hz v u hv hu μ hμ _ => ?_⟩
  exact nEy5 hv σ θ T.scalar (conjugate_val18 F.hφ T.mapped hv hu) z hz hμ hmon
    A B _ ht'.ne_zero hff ⟨i,rfl⟩ a b c d hm hw

theorem Twist.guard (T : Twist φ δ σ θ)
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H) ≠ 0) (hd : Follows φ H d₀ δ) (hdg : 3 ≤ H.degreeOf 3)
    (hv : H.totalDegree<2130706433) (ht : H.totalDegree*a<2130706433) (ha : 0<a)
    (hc : 100*H.totalDegree*a*a < 2130706433*(k+1)*(k+1))
    (hu : Banner.width H*t < 12*(k+1)) (hh : h≠0)
    (hr : h∈Banner.roof φ l a w (t+1)) (hl : l<2130706433) :
    ∃ W:Polynomial E, W≠0 ∧ W.natDegree*(k+1) ≤ (2130706433+1)*h.natDegree ∧
      ∀ z:E, W.eval z≠0 → ∀ f∈parts h, coeffDer δ f=0 → k<copies h f → Protect φ σ f z := by
  refine nf18 hh (Protect φ σ) fun f hf he hk => T.protect (d₀:=d₀) (H:=H)
    ⟨hp,hφ,hn,hd,hdg,hv,ht,copies_pos hf,ha,?_,?_⟩ hh hr hf he ?_
  · exact hc.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hk)
  · exact hu.trans_le (Nat.mul_le_mul_left _ hk)
  exact (Banner.mem_palette.mp hr).1.trans_lt hl

end Gate18
end Aster71.Plane
end
end
section
section FacetToll
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Local.siftedJet (hv : Local v φ.toRingHom u) (hd : Steady v δ) (hc : δ z=0)
    (hz : Holds v z 0) (hz' : IsAlgebraic E z) (hμ : 0<μ) (hh : h≠0)
    (hu : 0≤score v 0 h) (hl : h.natDegree≤l) (he : h.eval z≠0)
    (hm : ∀ f∈parts h, coeffDer δ f=0 → a<copies h f → f.eval z≠0 → lift v μ z f≤0) (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : slanted φ u μ τ z h) :
    ∀ (x y : ℚ), 0 ≤ x → 0 ≤ y →
      v.val (collision h l) ≤ x → v.val (moving δ h l ⌈τ⌉₊) ≤ y →
      collision h l ≠ 0 → moving δ h l ⌈τ⌉₊ ≠ 0 →
      0<a → (a:ℚ) < τ → 1 ≤ x/(μ*auctionWidth μ τ a*(τ-a)) + y/(τ*τ) := by
  intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
  have ht := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
  have h₁ := mul_pos (mul_pos hμ (auctionWidth_pos μ ht (by exact_mod_cast ha₀ : (0:ℚ)<a))) (sub_pos.mpr hlt)
  have h₂ : 0 < τ*τ := by positivity
  have h₃ := hv.sloped hz hh hu hs
  by_cases ht' : free v μ z h a
  · have hr := (auctionRetained ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
    exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂.le)
  let F := (parts h).filter (fun f => 0 < lift v μ z f)
  have ha' : ∃ f ∈ F, a < copies h f := by
    unfold free at ht'
    push Not at ht'
    obtain ⟨f,hf,hg,hb⟩ := ht'
    exact ⟨f,mem_filter.mpr ⟨hf,hg⟩,hb⟩
  obtain ⟨g,hg,hb⟩ := ha'
  obtain ⟨f,hf,hmax⟩ := exists_max_image F (copies h) ⟨g,hg⟩
  have hb' := hb.trans_le (hmax g hg)
  obtain ⟨hf,hg⟩ := mem_filter.mp hf
  have hfree : free v μ z h (copies h f) := fun j hj pos =>
    hmax j (mem_filter.mpr ⟨hj,pos⟩)
  have hd' : coeffDer δ f≠0 := by
    intro hd₀
    have he' : f.eval z≠0 := by
      obtain ⟨r,hr⟩ := (good hh hf).2.2
      intro he₀
      exact he (by rw [hr,Polynomial.eval_mul,he₀,zero_mul])
    exact hg.not_ge (hm f hf hd₀ hb' he')
  have hm' := (moving_gain_capped (a:=⌈τ⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
  have hcast : τ ≤ (⌈τ⌉₊:ℚ) := Nat.le_ceil _
  rw [Nat.cast_min] at hm'
  by_cases ht'' : (copies h f:ℚ)≤τ
  · rw [min_eq_right (ht''.trans hcast)] at hm'
    have hr := (auctionRetained hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
    have hq := auction_ratio hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
      (by exact_mod_cast hb'.le : (a:ℚ) ≤ copies h f) ht''
    have hz₂ : (τ*τ-(copies h f:ℚ)*copies h f)/(τ*τ) ≤ x/(μ*auctionWidth μ τ a*(τ-a)) := by
      rw [div_le_div_iff₀ h₂ h₁]
      exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
    refine le_trans ?_ (add_le_add hz₂ (div_le_div_of_nonneg_right hm' h₂.le))
    rw [← add_div,sub_add_cancel,div_self h₂.ne']
  have hh' := le_of_not_ge ht''
  exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr
    ((mul_le_mul (le_min hcast hh') hh' ht.le (ht.le.trans (le_min hcast hh'))).trans hm'))

end Aster71.Gauge
end
end FacetToll

section FacetDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

variable {d₀ : Derivation ℤ E E}

theorem Setting.siftedJet [CharP Φ 2130706433]
    (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hf : Fractions φ.toRingHom) (hd : Follows φ H d₀ δ)
    (hi : Function.Injective ζ) (hz : ∀ z,d₀ (ζ z)=0)
    (ha : ∀ z∈I₀,Aligned d₀ (j₀ z) 3) (hs : b₀-1≤s) (ht : u₀-3+1≤t)
    (hh : h≠0) (hp : h∈Banner.roof φ l a b n) (hl : l<2130706433)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    {Q₀ : Polynomial E} (hq : Q₀≠0)
    (hguard : ∀ z∈I₀, Q₀.eval (ζ z) ≠ 0 → ∀ f∈parts h, coeffDer δ f=0 →
      k<copies h f → f.eval (algebraMap E Φ (ζ z))≠0 →
      lift (v₀ z) μ (algebraMap E Φ (ζ z)) f ≤ 0)
    (hslant : ∀ z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h) :
    (I₀.card:ℚ) ≤ (Q₀.natDegree:ℚ) + auctionCost l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t) := by
  have hcap := main_cap hb.scene.standard hp
  have hlen := (Banner.mem_palette.mp hp).1
  let J₁ := I₀.filter fun z => Q₀.eval (ζ z)=0
  let I₁ := I₀.filter fun z => Q₀.eval (ζ z)≠0
  have ht₁ : J₁.card ≤ Q₀.natDegree :=
    Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq hi.injOn (fun z hz => (mem_filter.mp hz).2)
  have hsplit₁ : J₁.card + I₁.card = I₀.card :=
    card_filter_add_card_filter_not (s:=I₀) _
  rw [←hsplit₁,Nat.cast_add]
  refine add_le_add (Nat.cast_le.mpr ht₁) ?_
  let I := I₁.filter fun z => h.eval (algebraMap E Φ (ζ z))≠0
  let J₀ := I₁.filter fun z => h.eval (algebraMap E Φ (ζ z))=0
  have hsI : I ⊆ I₀ := (filter_subset _ I₁).trans (filter_subset ..)
  have ht₀ : J₀.card ≤ l := by
    have hg := (algebraMap E Φ).injective.comp hi
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
      (fun z hz => (mem_filter.mp hz).2)).trans hlen
  have hsplit : J₀.card + I.card = I₁.card :=
    card_filter_add_card_filter_not (s:=I₁) _
  have hg := hd.growth hb.scene.standard hb.model.law hs ht hcap
  have he := collision_ne hh (hlen.trans_lt hl) l
  have he' := moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
  have hx := hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
    (collision_space E hh hlen) he hsI
  have hy := hb.sumPlus (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
    (moving_space E hh δ l ⌈τ⌉₊) he' hsI
  rw [charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
  rw [charge_add,charge_mul,charge_mul] at hy
  push_cast at hy
  let L := collision h l
  let R := moving δ h l ⌈τ⌉₊
  let x := fun z => max 0 ((v₀ z).val L)
  let y := fun z => max 0 ((v₀ z).val R)
  have h₁ : (∑ z∈I,x z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b := by
    unfold ticket x L
    linarith only [hx]
  have h₂ : (∑ z∈I,y z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
      (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t := by
    unfold ticket y R
    linarith only [hy]
  have h₃ : ∀ z ∈ I, 1 ≤ x z/(μ*auctionWidth μ τ k*(τ-k)) + y z/(τ*τ) := by
    intro z hI
    obtain ⟨hz₀,hne⟩ := mem_filter.mp hI
    obtain ⟨hZ,hgood⟩ := mem_filter.mp hz₀
    have hv := hb.points z hZ
    have hh₀ := hb.scene.orders z hZ
    rw [thick_one,aeval_eq_eval] at hh₀
    exact hv.siftedJet (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
      (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
      (hguard z hZ hgood) hk.le hτ (hslant z hZ) (x z) (y z)
      (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ hk
  have h₄ := sum_le_sum h₃
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
  have hpτ := lt_of_le_of_lt (Nat.cast_nonneg _) hk
  have hW := auctionWidth_pos μ hpτ (by exact_mod_cast hk₀ : (0:ℚ)<k)
  rw [←hsplit,Nat.cast_add,auctionCost,add_assoc]
  refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
  · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
  exact div_le_div_of_nonneg_right h₂ (by positivity)

end Aster71.Deck
end
end FacetDeck
end
