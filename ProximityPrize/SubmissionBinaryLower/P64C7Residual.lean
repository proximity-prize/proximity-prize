import ProximityPrize.SubmissionBinaryLower.P64C7Lift
import ProximityPrize.SubmissionBinaryLower.P64C7Multiples
import ProximityPrize.SubmissionBinaryLower.P64C6Step
set_option Elab.async false

-- merged module P64C7Rank
section Merged_P64C7Rank
set_option Elab.async false

/-!
# The bounded-pole count in rank form

The image of `V^s` times the input box and the independent lifted monomials
form disjoint subspaces of the broad-box image. Truncated multiples of `S`
provide the complementary lower bound on its kernel.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Rank

open Polynomial P64Found P64C7 P64C7Boxes P64C7Truncation P64C7Multiples P64C7Lift Module

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

lemma Vpow_support (G : Tri) (s h q e : ℕ) (hG : G ∈ supp (inputBox s h q e)) :
    (Polynomial.X : Tri) ^ s * G ∈ supp (broadBox s h q e) := by
  intro a b l hnot
  unfold c3
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hb
  · apply hG a (b - s) l
    intro hp
    have hm := (mem_input s h q e a (b - s) l).mp hp
    apply hnot
    apply (mem_broad s h q e a b l).mpr
    refine ⟨hm.1, by omega, ?_⟩
    have heq : q * b = q * (b - s) + q * s := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hb]
    omega
  · simp

lemma lifted_subset_broad (Λ : Finset (ℕ × ℕ)) (s h q e ν : ℕ)
    (hΛ : ∀ p ∈ Λ, p.1 < s ∧ p.2 < min ν s) :
    lifted Λ q (e + q * s) ⊆ broadBox s h q e := by
  rintro ⟨a, b, l⟩ hp
  obtain ⟨hpair, hwt⟩ := (mem_lifted Λ q (e + q * s) a b l).mp hp
  have hb := hΛ (a, b) hpair
  exact (mem_broad s h q e a b l).mpr ⟨hb.1, by omega, hwt⟩

lemma residual_le_box (s : ℕ) (S : Tri) : residualIdeal s S ≤ boxIdeal s S := by
  apply Ideal.span_le.mpr
  intro R hR
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
  rcases hR with rfl | rfl
  · simpa [U] using U_pow_mem s S
  · exact S_mem _ _

noncomputable def phi (S : Tri) (s h q e : ℕ) :
    supp (F := F) (inputBox s h q e) →ₗ[F] (Tri ⧸ residualIdeal s S) :=
  (Ideal.Quotient.mkₐ F (residualIdeal s S)).toLinearMap.comp
    ((LinearMap.mulLeft F ((Polynomial.X : Tri) ^ s)).comp (supp (inputBox s h q e)).subtype)

lemma range_phi_le (S : Tri) (s h q e : ℕ) :
    LinearMap.range (phi S s h q e) ≤
      LinearMap.range (quotientMap s S (broadBox s h q e)) := by
  rintro _ ⟨G, rfl⟩
  exact ⟨⟨_, Vpow_support G.1 s h q e G.2⟩, rfl⟩

lemma range_lift_le (S : Tri) (Λ : Finset (ℕ × ℕ)) (s h q e ν : ℕ)
    (hΛ : ∀ p ∈ Λ, p.1 < s ∧ p.2 < min ν s) :
    LinearMap.range (quotientMap s S (lifted Λ q (e + q * s))) ≤
      LinearMap.range (quotientMap s S (broadBox s h q e)) := by
  rintro _ ⟨G, rfl⟩
  exact ⟨⟨G.1, supp_mono (lifted_subset_broad Λ s h q e ν hΛ) G.2⟩, rfl⟩

lemma lifted_map_injective (S : Tri) (s : ℕ) (LT : Finset (ℕ × ℕ × ℕ))
    (hind : ∀ R ∈ supp (F := F) LT, R ∈ boxIdeal s S → R = 0) :
    Function.Injective (quotientMap s S LT) := by
  apply (injective_iff_map_eq_zero (quotientMap s S LT)).mpr
  intro G hG
  apply Subtype.ext
  apply hind G.1 G.2
  apply residual_le_box s S
  change Ideal.Quotient.mkₐ F _ G.1 = 0 at hG
  rw [Ideal.Quotient.mkₐ_eq_mk] at hG
  exact Ideal.Quotient.eq_zero_iff_mem.mp hG

lemma ranges_disjoint (S : Tri) (s h q e : ℕ) (LT : Finset (ℕ × ℕ × ℕ))
    (hind : ∀ R ∈ supp (F := F) LT, R ∈ boxIdeal s S → R = 0) :
    Disjoint (LinearMap.range (phi S s h q e)) (LinearMap.range (quotientMap s S LT)) := by
  rw [disjoint_iff_inf_le]
  rintro v ⟨⟨G, hG⟩, ⟨L, hL⟩⟩
  have heq : Ideal.Quotient.mkₐ F (residualIdeal s S) L.1 =
      Ideal.Quotient.mkₐ F (residualIdeal s S) ((Polynomial.X : Tri) ^ s * G.1) := hL.trans hG.symm
  simp only [Ideal.Quotient.mkₐ_eq_mk] at heq
  have hd := Ideal.Quotient.eq.mp heq
  have hv : (Polynomial.X : Tri) ^ s * G.1 ∈ boxIdeal s S :=
    Ideal.mul_mem_right _ _ (V_pow_mem s S)
  have hLj : L.1 ∈ boxIdeal s S := by
    have hh := add_mem (residual_le_box s S hd) hv
    simpa only [sub_add_cancel] using hh
  have hzero := hind L.1 L.2 hLj
  rw [Submodule.mem_bot]
  calc v = quotientMap s S LT L := hL.symm
    _ = 0 := by
      change Ideal.Quotient.mkₐ F _ L.1 = 0
      rw [hzero, map_zero]

theorem rank_bound_of_independent (S : Tri) (s h q d e ν : ℕ) (Λ : Finset (ℕ × ℕ))
    (hS : S.map (Polynomial.constantCoeff (R := Polynomial F)) ≠ 0)
    (hY : S.natDegree ≤ h) (hW : WtLE 0 q 1 d S)
    (hΛ : ∀ p ∈ Λ, p.1 < s ∧ p.2 < min ν s)
    (hind : ∀ R ∈ supp (F := F) (lifted Λ q (e + q * s)), R ∈ boxIdeal s S → R = 0) :
    finrank F (LinearMap.range (phi S s h q e)) + (multiplesBox s q d e).card +
      (lifted Λ q (e + q * s)).card ≤ (broadBox s h q e).card := by
  let L := LinearMap.range (quotientMap s S (lifted Λ q (e + q * s)))
  let V := LinearMap.range (phi S s h q e)
  have hLdim : finrank F L = (lifted Λ q (e + q * s)).card := by
    rw [LinearMap.finrank_range_of_inj (lifted_map_injective S s _ hind), finrank_supp]
  have hdis : Disjoint V L := ranges_disjoint S s h q e _ hind
  have hsup : V ⊔ L ≤ LinearMap.range (quotientMap s S (broadBox s h q e)) :=
    sup_le (range_phi_le S s h q e) (range_lift_le S Λ s h q e ν hΛ)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq V L
  rw [hdis.eq_bot, finrank_bot, add_zero, hLdim] at hd
  have hu := Submodule.finrank_mono hsup
  have hm := quotient_budget S s h q d e hS hY hW
  change finrank F V + (multiplesBox s q d e).card + (lifted Λ q (e + q * s)).card ≤ _
  omega

/-- Theorem DLT in rank form, including the independent-monomial cardinality bound. -/
theorem rank_bound (S : Tri) (s μ ν h q d e : ℕ) (R'' : Polynomial (Polynomial F))
    (hS : OrdAtLeast μ S)
    (hS0 : S.map (Polynomial.constantCoeff (R := Polynomial F)) = Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) (hY : S.natDegree ≤ h) (hW : WtLE 0 q 1 d S) :
    ∃ Λ : Finset (ℕ × ℕ), (∀ p ∈ Λ, p.1 < s ∧ p.2 < min ν s) ∧
      (tri s).card - (tri (s - μ)).card ≤ Λ.card ∧
      finrank F (LinearMap.range (phi S s h q e)) + (multiplesBox s q d e).card +
        (lifted Λ q (e + q * s)).card ≤ (broadBox s h q e).card := by
  have hR'' : R'' ≠ 0 := by intro hz; simp [hz] at hu
  have hSmap : S.map (Polynomial.constantCoeff (R := Polynomial F)) ≠ 0 := by
    rw [hS0]
    exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hR''
  obtain ⟨Λ, hΛ, hcard, hind⟩ := exists_lifted_independent s μ ν S R'' hS hS0 hu
  exact ⟨Λ, hΛ, hcard, rank_bound_of_independent S s h q d e ν Λ hSmap hY hW hΛ (hind q _)⟩

end P64C7Rank
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Rank

-- merged module P64C7Counts
section Merged_P64C7Counts
set_option Elab.async false

/-!
# A polynomial upper bound for the bounded-pole rank

The leading terms are `s(h-mu)e + (d-q*mu)s²`. The lower-order terms are
bounded without evaluating a coefficient box or dividing a large sum.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Counts

open P64Found P64C7 P64C7Boxes P64C7Rank Module

lemma broad_split (s h q e : ℕ) :
    (broadBox s h q e).card =
      (∑ b ∈ Finset.range s, s * (e + q * s + 1 - q * b)) + (inputBox s h q e).card := by
  rw [broadBox, card_input, Nat.add_comm h s, Finset.sum_range_add, card_input]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [Nat.mul_add]
  omega

theorem broad_budget (s h q d e : ℕ) :
    (broadBox s h q e).card ≤ (multiplesBox s q d e).card +
      (inputBox s h q e).card + s * s * d := by
  have ht : ∀ b ∈ Finset.range s, s * (e + q * s + 1 - q * b) ≤
      s * (e + q * s + 1 - (d + q * b)) + s * d := by
    intro b _
    calc _ ≤ s * ((e + q * s + 1 - (d + q * b)) + d) :=
        Nat.mul_le_mul_left s (by omega)
      _ = _ := by ring
  have hs := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib, ← card_multiples] at hs
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs
  rw [broad_split]
  nlinarith

lemma input_upper (s h q e : ℕ) : (inputBox s h q e).card ≤ s * h * (e + 1) := by
  rw [card_input]
  calc _ ≤ ∑ _ ∈ Finset.range h, s * (e + 1) :=
        Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left s (Nat.sub_le _ _)
    _ = _ := by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

lemma card_tri_sum (s : ℕ) : (tri s).card = ∑ i ∈ Finset.range s, (i + 1) := by
  have hh := Finset.sum_range_succ' (fun i : ℕ => i) s
  simp only [add_zero] at hh
  rw [card_tri, ← hh, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm s (s + 1)]

lemma triangle_gap_lower (s μ : ℕ) (hμ : μ ≤ s) :
    μ * (s - μ) ≤ (tri s).card - (tri (s - μ)).card := by
  let t := s - μ
  have he : t + μ = s := Nat.sub_add_cancel hμ
  have hc : (tri s).card = (tri t).card + ∑ i ∈ Finset.range μ, (t + i + 1) := by
    conv_lhs => rw [← he, card_tri_sum, Finset.sum_range_add]
    rw [card_tri_sum]
  have hl : μ * t ≤ ∑ i ∈ Finset.range μ, (t + i + 1) := by
    calc μ * t = ∑ _ ∈ Finset.range μ, t := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by omega
  change μ * t ≤ (tri s).card - (tri t).card
  omega

theorem lifted_lower_coarse (Λ : Finset (ℕ × ℕ)) (s μ ν q e : ℕ)
    (hμ : μ ≤ s) (hν : ν ≤ s) (hΛ : ∀ p ∈ Λ, p.2 < ν)
    (hcard : (tri s).card - (tri (s - μ)).card ≤ Λ.card) :
    μ * (s - μ) * (e + q * (s - ν)) ≤ (lifted Λ q (e + q * s)).card := by
  have hbase := lifted_lower Λ q (e + q * s) ν hΛ
  have hsize := (triangle_gap_lower s μ hμ).trans hcard
  have he : q * (s - ν) + q * ν = q * s := by rw [← Nat.mul_add, Nat.sub_add_cancel hν]
  have hm := Nat.mul_le_mul_left q (Nat.sub_le ν 1)
  have hw : e + q * (s - ν) ≤ e + q * s + 1 - q * (ν - 1) := by omega
  exact (Nat.mul_le_mul hsize hw).trans hbase

def upper (s h q d μ ν e : ℕ) : ℕ :=
  s * (h - μ) * e + (d - q * μ) * s * s +
    s * (h + q * μ * ν + q * μ * μ) + μ * μ * e

lemma upper_algebra (s h q d μ ν e r : ℕ) (hμh : μ ≤ h) (hμs : μ ≤ s)
    (hνs : ν ≤ s) (hqd : q * μ ≤ d)
    (hb : r + μ * (s - μ) * (e + q * (s - ν)) ≤ s * h * (e + 1) + s * s * d) :
    r ≤ upper s h q d μ ν e := by
  have he : (upper s h q d μ ν e : ℤ) + (μ * (s - μ) * (e + q * (s - ν)) : ℕ) =
      (s * h * (e + 1) + s * s * d : ℕ) + (q : ℤ) * μ * μ * ν := by
    unfold upper
    push_cast
    rw [Nat.cast_sub hμh, Nat.cast_sub hqd, Nat.cast_sub hμs, Nat.cast_sub hνs]
    push_cast
    ring
  have hb' : (r : ℤ) + (μ * (s - μ) * (e + q * (s - ν)) : ℕ) ≤
      (s * h * (e + 1) + s * s * d : ℕ) := by exact_mod_cast hb
  have hn : (0 : ℤ) ≤ (q : ℤ) * μ * μ * ν := by positivity
  have hr : (r : ℤ) ≤ upper s h q d μ ν e := by omega
  exact_mod_cast hr

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

/-- The leading-coefficient form of DLT, with an explicit finite remainder. -/
theorem rank_upper (S : Tri) (s μ ν h q d e : ℕ) (R'' : Polynomial (Polynomial F))
    (hS : OrdAtLeast μ S)
    (hS0 : S.map (Polynomial.constantCoeff (R := Polynomial F)) = Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) (hY : S.natDegree ≤ h) (hW : WtLE 0 q 1 d S)
    (hμh : μ ≤ h) (hμs : μ ≤ s) (hνs : ν ≤ s) (hqd : q * μ ≤ d) :
    finrank F (LinearMap.range (phi S s h q e)) ≤ upper s h q d μ ν e := by
  obtain ⟨Λ, hΛ, hcard, hrank⟩ := rank_bound S s μ ν h q d e R'' hS hS0 hu hY hW
  have hΛν : ∀ p ∈ Λ, p.2 < ν := fun p hp =>
    lt_of_lt_of_le (hΛ p hp).2 (Nat.min_le_left _ _)
  have hl := lifted_lower_coarse Λ s μ ν q e hμs hνs hΛν hcard
  have hb := broad_budget s h q d e
  have hi := input_upper s h q e
  apply upper_algebra s h q d μ ν e _ hμh hμs hνs hqd
  omega

end P64C7Counts
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Counts

-- merged module P64C7Auxiliary
section Merged_P64C7Auxiliary
set_option Elab.async false

/-!
# A global auxiliary from the residual rank bound

The coefficient restriction maps a globally bounded polynomial to its local
box. A nonzero kernel element gives residual divisibility in the original
line coordinates.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Auxiliary

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Weights P64C6Boxes
  P64C7Truncation P64C7Boxes P64C7Rank Module

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

noncomputable def xLine (x : F) : Tri :=
  Polynomial.C (Polynomial.X - Polynomial.C (Polynomial.C x))

noncomputable def yLine (y : F[X]) : Tri :=
  Polynomial.X - Polynomial.C (Polynomial.C y)

def Residual (R H : Tri) (x : F) (y : F[X]) (s : ℕ) : Prop :=
  ∃ A B : Tri, yLine y ^ s * H = xLine x ^ s * A + R * B

lemma lineShift_degree_le (R : Tri) (x : F) (y : F[X]) :
    (lineShift R x y).natDegree ≤ R.natDegree := by
  change (Polynomial.map _ (Polynomial.taylor _ R)).natDegree ≤ R.natDegree
  exact Polynomial.natDegree_map_le.trans_eq (Polynomial.natDegree_taylor R _)

noncomputable def restriction (x : F) (y : F[X]) (D W q e h s : ℕ) :
    supp (F := F) (auxiliary D W q e h) →ₗ[F] supp (F := F) (inputBox s h q e) :=
  LinearMap.codRestrict (supp (inputBox s h q e))
    ((cut (inputBox s h q e)).comp
      ((P64C6Flat.lineShiftLM x y).comp (supp (auxiliary D W q e h)).subtype))
    (fun H => cut_mem _ _)


lemma shift_covered (x : F) (y : F[X]) (D W q e h s : ℕ)
    (hy : y.natDegree ≤ q) (H : Tri) (hH : H ∈ supp (auxiliary D W q e h)) :
    ∀ a b l, a < s → c3 (lineShift H x y) a b l ≠ 0 →
      (a, b, l) ∈ inputBox s h q e := by
  intro a b l ha hn
  have hne : H ≠ 0 := by
    intro hz
    simp [hz, lineShift, Polynomial.Bivariate.shift, c3] at hn
  have hc := auxiliary_caps D W q e h hne hH
  have hw := lineShift_weight H x y q e hc.2.2 hy a b l hn
  have hb0 : (lineShift H x y).coeff b ≠ 0 := by
    intro hz
    simp [c3, hz] at hn
  have hb := (Polynomial.le_natDegree_of_ne_zero hb0).trans (lineShift_degree_le H x y)
  exact (mem_input s h q e a b l).mpr ⟨ha, hb.trans_lt hc.2.1, by simpa using hw⟩

lemma residual_of_mem (R H : Tri) (x : F) (y : F[X]) (s : ℕ)
    (hm : (Polynomial.X : Tri) ^ s * lineShift H x y ∈ residualIdeal s (lineShift R x y)) :
    Residual R H x y s := by
  obtain ⟨A, B, he⟩ := Ideal.mem_span_pair.mp hm
  let inv := shiftHom (-(Polynomial.C x)) (-y)
  have hi (G : Tri) : inv (lineShift G x y) = G := by
    change shiftHom (-(Polynomial.C x)) (-y) (shiftHom (Polynomial.C x) y G) = G
    simpa [inv] using shiftHom_inverse (-(Polynomial.C x)) (-y) G
  have hx : inv (U : Tri) = xLine x := by
    simp [inv, U, xLine, shiftHom, Polynomial.taylor_apply, sub_eq_add_neg]
  have hv : inv (Polynomial.X : Tri) = yLine y := by
    simp [inv, yLine, shiftHom, Polynomial.taylor_apply, sub_eq_add_neg]
  have he' := congrArg inv he
  simp only [map_add, map_mul, map_pow, hi, hx, hv] at he'
  exact ⟨inv A, inv B, by simpa only [mul_comm] using he'.symm⟩

/-- The finite DLT dimension inequality gives a bounded, nonzero residual auxiliary. -/
theorem exists_auxiliary (R : Tri) (x : F) (y : F[X]) (D W q e h d s μ ν : ℕ)
    (R'' : Polynomial (Polynomial F)) (hy : y.natDegree ≤ q)
    (hRμ : OrdGE R x y μ)
    (hR0 : (lineShift R x y).map (Polynomial.constantCoeff (R := Polynomial F)) =
      Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) (hY : R.natDegree ≤ h) (hW : WtLE 0 q 1 d R)
    (hμh : μ ≤ h) (hμs : μ ≤ s) (hνs : ν ≤ s) (hqd : q * μ ≤ d)
    (hdim : P64C7Counts.upper s h q d μ ν e < (auxiliary D W q e h).card) :
    ∃ H : Tri, H ≠ 0 ∧ P64Caps.Weighted.weightedSupportDegree H D ≤ W ∧
      H.natDegree < h ∧ WtLE 0 q 1 e H ∧ Residual R H x y s := by
  classical
  let S := lineShift R x y
  let f := (phi S s h q e).comp (restriction x y D W q e h s)
  have hr := P64C7Counts.rank_upper S s μ ν h q d e R'' hRμ hR0 hu
    ((lineShift_degree_le R x y).trans hY) (lineShift_weight R x y q d hW hy)
    hμh hμs hνs hqd
  have hf : finrank F (LinearMap.range f) ≤ P64C7Counts.upper s h q d μ ν e :=
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans hr
  have hk : LinearMap.ker f ≠ ⊥ := by
    intro hz
    have he := f.finrank_range_add_finrank_ker
    rw [hz, finrank_bot, add_zero, finrank_supp] at he
    omega
  obtain ⟨H, hH, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hn' : H.1 ≠ 0 := fun hz => hn (Subtype.ext hz)
  have hc := auxiliary_caps D W q e h hn' H.2
  refine ⟨H.1, hn', hc.1, hc.2.1, hc.2.2, residual_of_mem R H.1 x y s ?_⟩
  have hm : (Polynomial.X : Tri) ^ s * cut (inputBox s h q e) (lineShift H.1 x y) ∈
      residualIdeal s S := by
    change Ideal.Quotient.mkₐ F _ _ = 0 at hH
    rw [Ideal.Quotient.mkₐ_eq_mk] at hH
    exact Ideal.Quotient.eq_zero_iff_mem.mp hH
  obtain ⟨A, hA⟩ := U_pow_dvd_sub_cut s (inputBox s h q e) (lineShift H.1 x y)
    (shift_covered x y D W q e h s hy H.1 H.2)
  have hd : lineShift H.1 x y - cut (inputBox s h q e) (lineShift H.1 x y) ∈
      residualIdeal s S := by
    rw [hA]
    exact Ideal.mul_mem_right _ _ (residual_U_mem s S)
  have ht := add_mem (Ideal.mul_mem_left _ ((Polynomial.X : Tri) ^ s) hd) hm
  simpa only [mul_sub, sub_add_cancel] using ht

end P64C7Auxiliary
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Auxiliary

-- merged module P64C7Residual
section Merged_P64C7Residual
set_option Elab.async false

/-!
# Residual divisibility along the finite flow

At a point missing from a curve, the vertical factor has constant coefficient
coprime to the horizontal prime. Coefficient induction cancels that factor
without constructing an infinite implicit-function solution.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Residual

open Polynomial P64C6Coordinates P64C7Auxiliary BCHKSSubstitutionVanish

section Cancellation

variable {B : Type*} [CommRing B] [IsDomain B]

theorem cancel_coefficients (π : B) (hπ : Prime π) (s m : ℕ)
    (g h : PowerSeries B) (hunit : ¬ π ∣ PowerSeries.constantCoeff g)
    (hprod : ∀ ρ ≤ m, π ^ s ∣ PowerSeries.coeff ρ (g * h)) :
    ∀ ρ ≤ m, π ^ s ∣ PowerSeries.coeff ρ h := by
  classical
  intro ρ
  induction ρ using Nat.strong_induction_on with
  | ind ρ ih =>
    intro hρ
    have hsum : π ^ s ∣ ∑ p ∈ (Finset.antidiagonal ρ).erase (0, ρ),
        PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 h := by
      apply Finset.dvd_sum
      intro p hp
      obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
      have he := Finset.mem_antidiagonal.mp hp
      have hlt : p.2 < ρ := by
        by_contra hn
        apply hne
        apply Prod.ext <;> omega
      exact dvd_mul_of_dvd_right (ih p.2 hlt (hlt.le.trans hρ)) _
    have hh := hprod ρ hρ
    rw [PowerSeries.coeff_mul,
      ← Finset.sum_erase_add _ _ (show (0, ρ) ∈ Finset.antidiagonal ρ by simp)] at hh
    have hc : π ^ s ∣ PowerSeries.coeff 0 g * PowerSeries.coeff ρ h := by
      simpa only [add_sub_cancel_left] using dvd_sub hh hsum
    exact hπ.pow_dvd_of_dvd_mul_left s
      (by simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hunit) hc

end Cancellation

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

lemma theta_xLine (R : Tri) (P : F[X]) (x z : F) (m : ℕ) :
    theta R P z m (xLine x) = PowerSeries.C (Polynomial.X - Polynomial.C x) := by
  rw [theta_eq_curveEval]
  simp [xLine, reorder, P64C6Res.curveEval, P64C6Flow.Ev,
    Polynomial.Bivariate.swap_Y, Polynomial.Bivariate.swap_C_C]

lemma triEval_yLine (P y : F[X]) (z : F) :
    triEval (yLine y) z P = P - Polynomial.C (y.eval z) := by
  simp [yLine, triEval, specializeZ]

/-- A residual auxiliary contributes the full horizontal multiplicity at a missing point. -/
theorem theta_residual_order (R H : Tri) (x z : F) (P y : F[X]) (s m ρ : ℕ)
    (hflat : Residual R H x y s) (hmiss : P.eval x ≠ y.eval z)
    (hcurve : triEval R z P = 0) (hρ : ρ ≤ m) :
    (Polynomial.X - Polynomial.C x) ^ s ∣ PowerSeries.coeff ρ (theta R P z m H) := by
  obtain ⟨A, B, he⟩ := hflat
  let π : F[X] := Polynomial.X - Polynomial.C x
  let g := theta R P z m (yLine y) ^ s
  have hunit : ¬ π ∣ PowerSeries.constantCoeff g := by
    rw [Polynomial.dvd_iff_isRoot]
    change ¬ Polynomial.eval x (PowerSeries.constantCoeff g) = 0
    dsimp [g]
    rw [map_pow, constantCoeff_theta, triEval_yLine]
    simpa using pow_ne_zero s (sub_ne_zero.mpr hmiss)
  apply cancel_coefficients π (Polynomial.prime_X_sub_C x) s m g (theta R P z m H) hunit
    (fun k hk => ?_) ρ hρ
  have hmul : (PowerSeries.X : PowerSeries (F[X])) ^ (m + 1) ∣ theta R P z m (R * B) := by
    rw [map_mul]
    exact dvd_mul_of_dvd_left (theta_self R P z m hcurve) _
  have hz := PowerSeries.X_pow_dvd_iff.mp hmul k (by omega)
  have ht := congrArg (theta R P z m) he
  rw [map_mul, map_pow, map_add, map_mul, map_pow, theta_xLine] at ht
  change g * theta R P z m H = _ at ht
  rw [ht, map_add, hz, add_zero, ← map_pow, PowerSeries.coeff_C_mul]
  exact dvd_mul_right _ _

end P64C7Residual
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Residual
