import ProximityPrize.SubmissionLower.HigherCurve
import ProximityPrize.SubmissionLower.AugMore88
import ProximityPrize.SubmissionLower.Shrunk88
import ProximityPrize.SubmissionLower.Rent89

section Pack
/-! Simultaneous symbolic powers can begin at different orders.
    The retained surfaces have offset 11. Head primes have offset zero.
    The shadow argument and its normalization use the common step index. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace Koala6979.ShiftedPanel
open MvPolynomial Finset Koala6977.HigherDetect Koala6977.Shadow
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}
local notation "R" => MvPolynomial (Fin n) K

/-- A version of HigherCurve.curved_of_detect with an arbitrary starting
    symbolic order δ i on each prime, tested only up to the required horizon. -/
theorem shifted_curve {ι : Type*} (T : Finset ι)
    (pr : ι → Ideal R) [∀ i, (pr i).IsPrime]
    (δ : ι → ℕ) {L : ℕ} {a b : Fin n → K}
    (J : Finset (Fin n →₀ ℕ)) (hJ : ∀ x ∈ J, ∀ y, y ≤ x → y ∈ J)
    (V : ℕ → Submodule K R) [∀ i, FiniteDimensional K (V i)]
    (hv : ∀ f r, f ∈ V r ↔ f.support ⊆ J ∧ ∀ i ∈ T, Sym (pr i) (δ i + r) f)
    (detectPoint : ∀ i ∈ T, ∀ k < δ i + L, ∀ x : R,
      x.support ⊆ J → Sym (pr i) (k+1) x → Sym (pr i) (k+1) (dir a x) →
      Sym (pr i) (k+1) (dir b x) → Sym (pr i) (k+2) x) :
    Antitone V ∧ Curved (fun r => (Module.finrank K (V r) : ℤ)) 0 L := by
  have ant : Antitone V := by
    intro i j hij x hx
    obtain ⟨hxJ,hxT⟩ := (hv x j).mp hx
    exact (hv x i).mpr ⟨hxJ,fun t ht =>
      Ideal.pow_le_pow_right (Nat.add_le_add_left hij (δ t)) (hxT t ht)⟩
  have drop (v : Fin n → K) (k : ℕ) (x : R) (hx : x ∈ V (k+1)) :
      direction v x ∈ V k := by
    obtain ⟨hxJ,hxT⟩ := (hv x (k+1)).mp hx
    exact (hv _ k).mpr ⟨dir_support v hJ hxJ,fun t ht => dir_sym v (hxT t ht)⟩
  refine ⟨ant, curved_of_shadow V (direction a) (direction b) ant
    (drop a) (drop b) (dir_comm a b) ?_⟩
  intro k hk x hx ha hb
  obtain ⟨hxJ,hxT⟩ := (hv x (k+1)).mp hx
  refine (hv x (k+2)).mpr ⟨hxJ,?_⟩
  intro t ht
  exact detectPoint t ht (δ t + k) (by omega) x hxJ
    (hxT t ht) (((hv _ _).mp ha).2 t ht) (((hv _ _).mp hb).2 t ht)

/-- Supply over the positive layers, with the first 14 original layers waived.
    The zeroth shifted layer need not fill the complete support. -/
theorem rank_pos {k : ℕ} (hk : 0 < k) {N : ℕ → ℕ} {S M shift : ℕ}
    (anti : Antitone N) (hc : Curved (fun i => (N i : ℤ)) 0 k)
    (h0 : N 0 ≤ S)
    (hs : ∃ t, M - shift*S ≤ ∑ i ∈ range t, N (i+1))
    (hm : (2*k+3*shift)*S < 3*M + 2*S) : 0 < N k := by
  by_contra! h
  have hz : N k = 0 := by omega
  obtain ⟨q,ht⟩ := hs
  have upper : (∑ i ∈ range q, N (i+1)) ≤ ∑ i ∈ range k, N (i+1) := by
    by_cases h' : q ≤ k
    · exact sum_le_sum_of_subset (range_mono h')
    apply le_of_eq
    symm
    refine sum_subset (range_mono (by omega : k ≤ q)) ?_
    intro i _ hi
    have he : k ≤ i + 1 := by simp at hi; omega
    exact Nat.eq_zero_of_le_zero ((anti he).trans_eq hz)
  have hsum := ht.trans upper
  have hprefix : (∑ i ∈ range k, N (i+1)) + N 0 = (∑ i ∈ range k, N i) := by
    rw [← sum_range_succ', sum_range_succ,hz,add_zero]
  have hchord := interval (fun i => (N i : ℤ)) 0 k (by rwa [Nat.zero_add])
  simp only [Nat.zero_add,hz] at hchord
  rw [← Nat.cast_sum] at hchord
  have hh : t 0 = 0 := by decide
  have hj : 3*(t k-t 0)*(k:ℤ) - cost 0 k = (2*(k:ℤ)+1)*t k := by
    unfold t cost
    push_cast
    ring
  rw [hj,hh,sub_zero,Nat.cast_zero,mul_zero,add_zero,mul_comm (2*(k:ℤ)+1),
    mul_assoc (t k),mul_comm 3 (t k),mul_assoc (t k)] at hchord
  have tp : 0 < t k := by
    unfold t
    exact mul_pos (by omega) (by omega)
  have hrate := (mul_le_mul_iff_right₀ tp).mp hchord
  have hnat : 3 * (∑ i ∈ range k, N i) ≤ (2*k+1)*N 0 := by
    exact_mod_cast hrate
  have hside : M + N 0 ≤ (∑ i ∈ range k, N i) + shift*S := by omega
  have low := Nat.mul_le_mul_left 3 hside
  have bnd : ((2*k+1)-3)*N 0 ≤ ((2*k+1)-3)*S := Nat.mul_le_mul_left _ h0
  rw [Nat.sub_mul,Nat.sub_mul,add_mul,add_mul,one_mul,one_mul] at bnd
  have hkn : 3*N 0 ≤ (2*k+1)*N 0 := Nat.mul_le_mul_right _ (by omega)
  have hks : 3*S ≤ (2*k+1)*S := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul,one_mul] at hkn hks hnat
  rw [add_mul, mul_assoc 3] at hm
  rw [mul_add,mul_add] at low
  omega

theorem profile402 : 844 * 1857289729142357 < 3 * 527546744710559028 := by decide
theorem profile405 : 850 * 1857289729142357 < 3 * 527546744710559028 := by decide

/-- Combines the retained order R and the head order H without forcing them
    to be equal. The numerical certificate will use R=413 and H=402. -/
theorem pay {ret H cap rent gate u rem x f w h d charge : ℕ}
    (budget : 1920*430*(gate+1) ≤ 1920*ret*(cap+1)+H*rent)
    (order : ret*(u*1920)*(cap+1) ≤ d*charge+rem)
    (debit : w = H*h + (d*f+rem))
    (head : u*rent ≤ h) (lower : x ≤ f) :
    1920*u*430*(gate+1) + d*x ≤ d*charge+w := by
  rw [debit]
  calc
    _ = u*(1920*430*(gate+1))+d*x := by ring
    _ ≤ u*(1920*ret*(cap+1)+H*rent)+d*f :=
       Nat.add_le_add (Nat.mul_le_mul_left _ budget) (Nat.mul_le_mul_left _ lower)
    _ = ret*(u*1920)*(cap+1)+H*(u*rent)+d*f := by ring
    _ ≤ d*charge+rem+H*h+d*f := by gcongr
    _ = _ := by ring

#print axioms shifted_curve
#print axioms rank_pos
#print axioms pay
end
end Koala6979.ShiftedPanel
end Pack

section Pack
/-! Two offset symbolic filtrations for the 402/413 and 405/416 payments. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

namespace Koala6979.Join03
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row PoleData embed extend OrderAt InBox Shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (genToGeo orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_pos_of_mem orderAtPrimeGen_mul height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo
  exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two
  mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (Sym sym_iff PrimeCases)
open scoped BigOperators Classical

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {w:Word} {Γ:Finset K} {s:Messages}


variable {T:Finset Surface}

/-- Combine the augmented family at order k and the retained family at
    order k+11. No disjointness assumption on their sets of primes is needed. -/
theorem shiftedAug (wt : Surface → ℕ) (hb : ∀ P ∈ T, Branch w P) (H : Head w)
    {k : ℕ} (hk : 0 < k) (hwide : k ≤ 755)
    (mass : (2*k+3*14)*Part41.supportSize < 3*Part41.sourceMass+2*Part41.supportSize) :
    ∃ W ∈ Part41.layer (data wt hb) jetColumns24000 (k+11),
      W ≠ 0 ∧ H.product ^ k ∣ W := by
  let S := T ∪ H.factors.image principal
  have hp (P : Surface) (hP : P ∈ S) : P.IsPrime := by
    rcases mem_union.mp hP with ht | hi
    · exact (hb P ht).prime
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    exact principal_prime (H.irr f hf)
  have test (P : Surface) (hP : P ∈ S) : @Testable P (hp P hP) := by
    letI : P.IsPrime := hp P hP
    rcases mem_union.mp hP with ht | hi
    · exact (hb P ht).smooth.testable
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    exact principal_test (H.irr f hf) (H.top f hf).1 (H.top f hf).2
  let D := data wt hb
  let E := native S wt hp
  let V := fun i => Part41.layer E jetColumns24000 i ⊓
    Part41.layer D jetColumns24000 (11+i)
  let q : S → Surface := fun i => i.val
  let δ : S → ℕ := fun i => if q i ∈ T then 11 else 0
  letI : ∀ i,(q i).IsPrime := fun i => hp i i.property
  letI : ∀ i,Module.Finite GenericField (V i) := by
    intro i
    letI := Part41.layer_finite E jetColumns24000 i
    exact Submodule.finiteDimensional_of_le
      (show V i ≤ Part41.layer E jetColumns24000 i from inf_le_left)
  have hV (f : Jets) (i : ℕ) :
      f ∈ V i ↔ f.support ⊆ jetColumns24000 ∧
        ∀ a ∈ univ, Sym (q a) (δ a + i) f := by
    constructor
    · intro h
      obtain ⟨supp,ord⟩ := (Part41.mem_layer E).mp h.1
      refine ⟨supp,?_⟩
      intro a _
      by_cases ht : q a ∈ T
      · rw [show δ a = 11 by simp [δ,ht]]
        exact ((Part41.mem_layer D).mp h.2).2 (q a) ht
      rw [show δ a = 0 by simp [δ,ht],Nat.zero_add]
      exact ord (q a) a.property
    · rintro ⟨supp,ord⟩
      refine ⟨(Part41.mem_layer E).mpr ⟨supp,?_⟩,
        (Part41.mem_layer D).mpr ⟨supp,?_⟩⟩
      · intro P hP
        have ha := ord ⟨P,hP⟩ (mem_univ _)
        exact Ideal.pow_le_pow_right (Nat.le_add_left i _) ha
      intro P hP
      let a : S := ⟨P,mem_union_left _ hP⟩
      have ha := ord a (mem_univ _)
      have hq : q a ∈ T := hP
      rw [show δ a = 11 by simp [δ,hq]] at ha
      exact ha
  obtain ⟨a,b,hab⟩ := joint_test q (fun i => test i i.property)
  obtain ⟨ant,curved⟩ := ShiftedPanel.shifted_curve (a:=a) (b:=b) (L:=k)
    univ q δ jetColumns24000 columns_down V hV (by
      intro i _ j hj x _ hx ha hb'
      obtain ⟨f,g,hfg,hn⟩ := hab i
      have hd : δ i ≤ 11 := by unfold δ; split <;> omega
      exact test_step hfg hn (by omega : j < 766) hx ha hb')
  have supply (i : ℕ) : Part21.U w (14+i) ≤ V i := by
    intro W hW
    refine (hV W i).mpr ⟨Part21.support_spanAt (t:=Part21.limit (14+i)) hW,?_⟩
    intro j _
    by_cases ht : q j ∈ T
    · rw [show δ j + i = 14+i-3 by simp only [δ,if_pos ht]; omega]
      exact (sym_iff (P:=q j) (f:=W) (r:=14+i-3)).mpr
        ((hb (q j) ht).retains.span (hb (q j) ht).prime (14+i) hW)
    rw [show δ j = 0 by simp [δ,ht],Nat.zero_add]
    have hpr : q j ∈ H.factors.image principal :=
      (mem_union.mp (show q j ∈ S from j.property)).resolve_left ht
    have principal_order (P : Surface) (hP : P ∈ H.factors.image principal)
        [P.IsPrime] : Sym P i W := by
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hP
      have hdiv : f ∣ H.product := dvd_prod_of_mem (fun x : Jets => x) hf
      have hpow := H.early.span (14+i) hW
      rw [show 14+i-14=i by omega] at hpow
      exact (mem_maxPow_span_irred_iff (H.irr f hf) i W).mpr
        ((pow_dvd_pow_of_dvd hdiv _).trans hpow)
    exact principal_order (q j) hpr
  let N := fun i => Module.finrank GenericField (V i)
  have hn : Antitone N := fun _ _ h => Submodule.finrank_mono (ant h)
  have h₀ : N 0 ≤ Part41.supportSize := by
    letI := Part41.layer_finite E jetColumns24000 0
    exact (Submodule.finrank_mono (show V 0 ≤ Part41.layer E jetColumns24000 0
      from inf_le_left)).trans (le_of_eq
        ((Part41.ranks_zero E jetColumns24000).trans columns_card))
  have hs : ∃ t, Part41.sourceMass-14*Part41.supportSize ≤
      ∑ i ∈ range t, N (i+1) := by
    refine ⟨Part21.layers - 14, Nat.sub_le_iff_le_add'.mpr ?_⟩
    refine (shifted_mass_fixed w).trans (Nat.add_le_add_left (Finset.sum_le_sum ?_) _)
    intro i _
    rw [show 14+i+1 = 14+(i+1) by omega]
    exact Submodule.finrank_mono (supply (i+1))
  have positive := ShiftedPanel.rank_pos hk hn curved h₀ hs mass
  obtain ⟨W,hW,hne⟩ : ∃ W ∈ V k, W ≠ 0 := by
    by_contra! h
    have he : V k = ⊥ := eq_bot_iff.mpr h
    unfold N at positive
    rw [he,finrank_bot] at positive
    omega
  refine ⟨W,?_,hne,?_⟩
  · rw [Nat.add_comm k 11]
    exact hW.2
  have hw := ((Part41.mem_layer E).mp hW.1).2
  refine prod_power_dvd H.factors H.rel ?_
  intro f hf
  have hP : principal f ∈ S := mem_union_right _ (mem_image.mpr ⟨f,hf,rfl⟩)
  letI : (principal f).IsPrime := hp _ hP
  exact (mem_maxPow_span_irred_iff (H.irr f hf) k W).mp (hw (principal f) hP)

/-- Residual equation at order 416 with the debit of 405 head copies. -/
theorem shiftedPack (wt : Surface → ℕ) (hb : ∀ P ∈ T, Branch w P) (H : Head w)
    (ha : ∀ P ∈ T, H.product ∉ P)
    (mass : 850*Part41.supportSize < 3*Part41.sourceMass) :
    ∃ Q : Jets, Q ≠ 0 ∧ InBox (shape4 Q) (Part41.residual (shape4 H.product) 405) ∧
      Part41.OnAll (data wt hb) 416 Q := by
  obtain ⟨W,hW,hn,Q,he⟩ := shiftedAug wt hb H (k:=405) (by decide) (by decide) (by omega)
  have hq : Q ≠ 0 := fun hz => hn (by rw [he,hz,mul_zero])
  have bound := mem_box4Submodule_iff.mp (Part41.layer_box (data wt hb) columns_box _ hW)
  have on := ((Part41.mem_layer (data wt hb)).mp hW).2
  rw [he] at bound on
  refine ⟨Q,hq,?_,Part41.onAll_cancel (data wt hb) ha on⟩
  obtain ⟨hb₁,hj₁,ht₁⟩ := shape4_mul_eq (pow_ne_zero 405 H.ne) hq
  obtain ⟨hb₂,hj₂,ht₂⟩ := Part41.Slices88.powered88 H.ne 405
  simp only [InBox,Part41.residual,hb₁,hj₁,ht₁,hb₂,hj₂,ht₂] at bound ⊢
  omega

end
end Koala6979.Join03
#print axioms Koala6979.Join03.shiftedAug
#print axioms Koala6979.Join03.shiftedPack
end Pack

section Pack
/-! Two offset symbolic filtrations for the 402/413 and 405/416 payments. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

namespace Koala6979.Join03
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row PoleData embed extend OrderAt InBox Shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (genToGeo orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_pos_of_mem orderAtPrimeGen_mul height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo
  exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two
  mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (Sym sym_iff PrimeCases)
open scoped BigOperators Classical

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {w:Word} {Γ:Finset K} {s:Messages}


variable {T:Finset Surface}


open Koala6977.Shadow (derivative_of_square mem_square_of_directions)
open Koala6977.HigherDetect (DetectFirst dir detect_smooth detect_singular)
open MvPolynomial (pderiv)

/-- Surface orders are 11 steps ahead of the principal head orders. -/
structure PanelWindow (D : Part41.Surfaces GenericField Surface)
    (J : Part41.Columns) (H : Jets) where
  V : ℕ → Submodule GenericField Jets
  finite : ∀ i, Module.Finite GenericField (V i)
  anti : Antitone V
  wide : Part41.Losses (fun i => Module.finrank GenericField (V i)) 765
  zero : Module.finrank GenericField (V 0) ≤ Part41.supportSize
  supply : ∃ t, Part41.sourceMass - 14*Part41.supportSize ≤
    Part41.prefixMass (fun i => Module.finrank GenericField (V i)) t
  sub : ∀ k, V k ≤ Part41.layer D J (k+11)
  factor : ∀ k, ∀ W ∈ V k, H^k ∣ W

theorem PanelWindow.ranks_anti {D : Part41.Surfaces GenericField Surface}
    {J : Part41.Columns} {H : Jets} (P : PanelWindow D J H) :
    Antitone (fun i => Module.finrank GenericField (P.V i)) := by
  letI := P.finite
  exact fun _ _ h => Submodule.finrank_mono (P.anti h)

private theorem shifted_test_step {P:Surface} [P.IsPrime] {f g x:Jets} {a b:Fin 4 → GenericField}
    (hfg:TestPair P f g) (hn:dir a f * dir b g - dir a g * dir b f ∉ P)
    {j:ℕ} (hj:j < 777) (hx:Sym P (j+1) x)
    (ha:Sym P (j+1) (dir a x)) (hb:Sym P (j+1) (dir b x)) :
    Sym P (j+2) x:=by
  have hp:j+1 < K1.p:=by
    have:777 < K1.p:=by decide
    omega
  rcases hfg with ⟨hf,⟨ht,hg,hs⟩ | hd⟩
  · have det:DetectFirst P a b:=by
      intro y hy hya hyb l
      exact derivative_of_square P (pderiv l) hy
        (mem_square_of_directions P ht a b hf hg hn y hy hya hyb)
    exact detect_smooth hs det hp hx ha hb
  · have hall: ∀ y:Jets,y ∈ P → y.totalDegree ≤ x.totalDegree → f ∣ y:=
      fun y hy _ => hd y hy
    by_cases hfa:dir a f ∈ P
    · have hfb:dir b f ∉ P:=fun h =>
        hn (P.sub_mem (P.mul_mem_right _ hfa) (P.mul_mem_left _ h))
      exact detect_singular hf hfb hall hp le_rfl hx hb
    · exact detect_singular hf hfa hall hp le_rfl hx ha


theorem panelWindow (wt : Surface → ℕ) (hb : ∀ P ∈ T, Branch w P) (H : Head w) :
    Nonempty (PanelWindow (data wt hb) jetColumns24000 H.product) := by
  let S := T ∪ H.factors.image principal
  have hp (P : Surface) (hP : P ∈ S) : P.IsPrime := by
    rcases mem_union.mp hP with ht | hi
    · exact (hb P ht).prime
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    exact principal_prime (H.irr f hf)
  have test (P : Surface) (hP : P ∈ S) : @Testable P (hp P hP) := by
    letI : P.IsPrime := hp P hP
    rcases mem_union.mp hP with ht | hi
    · exact (hb P ht).smooth.testable
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    exact principal_test (H.irr f hf) (H.top f hf).1 (H.top f hf).2
  let D := data wt hb
  let E := native S wt hp
  let V := fun i => Part41.layer E jetColumns24000 i ⊓
    Part41.layer D jetColumns24000 (11+i)
  let q : S → Surface := fun i => i.val
  let δ : S → ℕ := fun i => if q i ∈ T then 11 else 0
  letI : ∀ i,(q i).IsPrime := fun i => hp i i.property
  letI : ∀ i,Module.Finite GenericField (V i) := by
    intro i
    letI := Part41.layer_finite E jetColumns24000 i
    exact Submodule.finiteDimensional_of_le
      (show V i ≤ Part41.layer E jetColumns24000 i from inf_le_left)
  have hV (f : Jets) (i : ℕ) :
      f ∈ V i ↔ f.support ⊆ jetColumns24000 ∧
        ∀ a ∈ univ, Sym (q a) (δ a + i) f := by
    constructor
    · intro h
      obtain ⟨supp,ord⟩ := (Part41.mem_layer E).mp h.1
      refine ⟨supp,?_⟩
      intro a _
      by_cases ht : q a ∈ T
      · rw [show δ a = 11 by simp [δ,ht]]
        exact ((Part41.mem_layer D).mp h.2).2 (q a) ht
      rw [show δ a = 0 by simp [δ,ht],Nat.zero_add]
      exact ord (q a) a.property
    · rintro ⟨supp,ord⟩
      refine ⟨(Part41.mem_layer E).mpr ⟨supp,?_⟩,
        (Part41.mem_layer D).mpr ⟨supp,?_⟩⟩
      · intro P hP
        have ha := ord ⟨P,hP⟩ (mem_univ _)
        exact Ideal.pow_le_pow_right (Nat.le_add_left i _) ha
      intro P hP
      let a : S := ⟨P,mem_union_left _ hP⟩
      have ha := ord a (mem_univ _)
      have hq : q a ∈ T := hP
      rw [show δ a = 11 by simp [δ,hq]] at ha
      exact ha
  obtain ⟨a,b,hab⟩ := joint_test q (fun i => test i i.property)
  obtain ⟨ant,curved⟩ := ShiftedPanel.shifted_curve (a:=a) (b:=b) (L:=766)
    univ q δ jetColumns24000 columns_down V hV (by
      intro i _ j hj x _ hx ha hb'
      obtain ⟨f,g,hfg,hn⟩ := hab i
      have hd : δ i ≤ 11 := by unfold δ; split <;> omega
      exact shifted_test_step hfg hn (by omega : j < 777) hx ha hb')
  have supply (i : ℕ) : Part21.U w (14+i) ≤ V i := by
    intro W hW
    refine (hV W i).mpr ⟨Part21.support_spanAt (t:=Part21.limit (14+i)) hW,?_⟩
    intro j _
    by_cases ht : q j ∈ T
    · rw [show δ j + i = 14+i-3 by simp only [δ,if_pos ht]; omega]
      exact (sym_iff (P:=q j) (f:=W) (r:=14+i-3)).mpr
        ((hb (q j) ht).retains.span (hb (q j) ht).prime (14+i) hW)
    rw [show δ j = 0 by simp [δ,ht],Nat.zero_add]
    have hpr : q j ∈ H.factors.image principal :=
      (mem_union.mp (show q j ∈ S from j.property)).resolve_left ht
    have principal_order (P : Surface) (hP : P ∈ H.factors.image principal)
        [P.IsPrime] : Sym P i W := by
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hP
      have hdiv : f ∣ H.product := dvd_prod_of_mem (fun x : Jets => x) hf
      have hpow := H.early.span (14+i) hW
      rw [show 14+i-14=i by omega] at hpow
      exact (mem_maxPow_span_irred_iff (H.irr f hf) i W).mpr
        ((pow_dvd_pow_of_dvd hdiv _).trans hpow)
    exact principal_order (q j) hpr
  let N := fun i => Module.finrank GenericField (V i)
  have hn : Antitone N := fun _ _ h => Submodule.finrank_mono (ant h)
  have h₀ : N 0 ≤ Part41.supportSize := by
    letI := Part41.layer_finite E jetColumns24000 0
    exact (Submodule.finrank_mono (show V 0 ≤ Part41.layer E jetColumns24000 0
      from inf_le_left)).trans (le_of_eq
        ((Part41.ranks_zero E jetColumns24000).trans columns_card))
  have hs : ∃ t, Part41.sourceMass-14*Part41.supportSize ≤
      ∑ i ∈ range t, N (i+1) := by
    refine ⟨Part21.layers - 14, Nat.sub_le_iff_le_add'.mpr ?_⟩
    refine (shifted_mass_fixed w).trans (Nat.add_le_add_left (Finset.sum_le_sum ?_) _)
    intro i _
    rw [show 14+i+1 = 14+(i+1) by omega]
    exact Submodule.finrank_mono (supply (i+1))

  have loss : Part41.Losses N 765 := by
    intro i hi
    have h := curved (i+1) (by omega) (by omega)
    change ((i+1:ℕ):ℤ) * ((N (i+1):ℤ) - (N (i+2):ℤ)) ≤
      (((i+1:ℕ):ℤ)+1) * ((N i:ℤ) - (N (i+1):ℤ)) at h
    change (i+1) * (N (i+1) - N (i+2)) ≤ (i+2) * (N i - N (i+1))
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_sub (hn (Nat.le_succ (i+1))),
      Int.natCast_sub (hn (Nat.le_succ i)),show ((i+2:ℕ):ℤ) = ((i+1:ℕ):ℤ)+1 by omega]
    exact h
  refine ⟨⟨V,inferInstance,ant,loss,h₀,hs,?_,?_⟩⟩
  · intro k W hW
    rw [Nat.add_comm k 11]
    exact hW.2
  intro k W hW
  have hw := ((Part41.mem_layer E).mp hW.1).2
  refine prod_power_dvd H.factors H.rel ?_
  intro f hf
  have hP : principal f ∈ S := mem_union_right _ (mem_image.mpr ⟨f,hf,rfl⟩)
  letI : (principal f).IsPrime := hp _ hP
  exact (mem_maxPow_span_irred_iff (H.irr f hf) k W).mp (hw (principal f) hP)


end
end Koala6979.Join03

namespace Koala6979.Solve12
def PanelFee (b j cap : ℕ) : Prop :=
  1920*430*(Pass86.gate+1) ≤ 1920*413*(cap+1)+402*rent88 b j
end Koala6979.Solve12

#print axioms Koala6979.Join03.panelWindow
end Pack
