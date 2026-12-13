import ProximityPrize.SubmissionBinaryLower.P64C7Residual
set_option Elab.async false
set_option autoImplicit false

/-!
For the missing-line interpolation, retain only the strip a+b≥s.
The power V^s already lies there. Multiplication by the equation of order μ
takes the strip a+b≥s−μ to the required strip, even after truncation modulo U^s.
This cuts the quadratic d·s² error to d·s²/2.
-/

namespace ProximityPrize.SubmissionBinaryLower.P64Strip41
open Polynomial P64Found P64C7 P64C7Boxes P64C6Boxes P64C7Rank P64C7Truncation P64C7Multiples Module

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

def flipA (s : ℕ) (u : ℕ × ℕ × ℕ) := (s - 1 - u.1, u.2)

def strip (s B μ : ℕ) (L : ℕ → ℕ) :=
  (box B (fun b => min s (b+μ)) L).image (flipA s)

theorem mem_strip (s B μ : ℕ) (L : ℕ → ℕ) (a b l : ℕ) :
    (a,b,l) ∈ strip s B μ L ↔ a<s ∧ b<B ∧ l<L b ∧ s≤a+b+μ := by
  rw [strip,Finset.mem_image]
  constructor
  · rintro ⟨⟨a',b',l'⟩,hp,eq⟩
    simp only [flipA,Prod.mk.injEq] at eq
    rw [mem_box] at hp
    obtain ⟨rfl,rfl,rfl⟩ := eq
    omega
  · rintro ⟨ha,hb,hl,hh⟩
    refine ⟨(s - 1 - a,b,l),?_,?_⟩
    · rw [mem_box]
      omega
    · simp only [flipA,Prod.mk.injEq]
      exact ⟨by omega,trivial⟩

theorem card_strip (s B μ : ℕ) (L : ℕ → ℕ) :
    (strip s B μ L).card = ∑ b ∈ Finset.range B, min s (b+μ) * L b := by
  rw [strip,Finset.card_image_of_injOn,card_box]
  rintro ⟨a,b,l⟩ ha ⟨a',b',l'⟩ hb he
  simp only [flipA,Prod.mk.injEq] at he ⊢
  simp only [Finset.mem_coe,mem_box] at ha hb
  omega

def wide (s h q e : ℕ) := strip s (s+h) 0 (fun b => e+q*s+1-q*b)
def mult (s μ q d e : ℕ) := strip s s μ (fun b => e+q*s+1-(d+q*b))

theorem mem_wide (s h q e a b l : ℕ) :
    (a,b,l) ∈ wide s h q e ↔ (a,b,l) ∈ broadBox s h q e ∧ s≤a+b := by
  rw [wide,mem_strip,mem_broad]
  omega

theorem mem_mult (s μ q d e a b l : ℕ) :
    (a,b,l) ∈ mult s μ q d e ↔ (a,b,l) ∈ multiplesBox s q d e ∧ s≤a+b+μ := by
  rw [mult,mem_strip,mem_multiples]
  omega

theorem rank_vs_boxes (S : Tri) (s μ h q d e : ℕ) (hS : OrdAtLeast μ S)
    (h0 : S.map (Polynomial.constantCoeff (R := Polynomial F)) ≠ 0)
    (hY : S.natDegree ≤ h) (hW : WtLE 0 q 1 d S) :
    finrank F (LinearMap.range (phi S s h q e)) + (mult s μ q d e).card ≤ (wide s h q e).card := by
  let BT := wide s h q e
  let MT := mult s μ q d e
  have sub : MT ⊆ multiplesBox s q d e := by
    rintro ⟨a,b,l⟩ hp
    exact ((mem_mult s μ q d e a b l).mp hp).1
  have hMT : ∀ p ∈ MT, p.1 < s := by
    rintro ⟨a,b,l⟩ hp
    exact ((mem_multiples s q d e a b l).mp (sub hp)).1
  have hcov : ∀ G ∈ supp (F := F) MT, ∀ a b l,
      a < s → c3 (S * G) a b l ≠ 0 → (a,b,l) ∈ BT := by
    intro G hG a b l ha hn
    refine (mem_wide s h q e a b l).mpr
      ⟨product_covered S G s h q d e hY hW (supp_mono sub hG) a b l ha hn,?_⟩
    have hg : OrdAtLeast (s-μ) G := by
      intro i j ij
      ext k
      exact hG i j k (by rw [show MT = mult s μ q d e from rfl,mem_mult]; omega)
    by_contra! h
    have zero := ordAtLeast_mul hS hg a b (by omega)
    exact hn (by simp [c3,zero])
  have hinj := multipleMap_injective S s BT MT h0 hMT hcov
  have hsub : LinearMap.range (multipleMap S BT MT) ≤ LinearMap.ker (quotientMap s S BT) := by
    rintro _ ⟨G, rfl⟩
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mkₐ F _ _ = 0
    rw [Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (multipleMap_mem S s BT MT hcov G)
  have hk : MT.card ≤ finrank F (LinearMap.ker (quotientMap s S BT)) := by
    rw [← finrank_supp (F := F) MT, ← LinearMap.finrank_range_of_inj hinj]
    exact Submodule.finrank_mono hsub
  have hi : LinearMap.range (phi S s h q e) ≤ LinearMap.range (quotientMap s S BT) := by
    rintro _ ⟨G, rfl⟩
    refine ⟨⟨_,?_⟩,rfl⟩
    intro a b l hn
    by_cases ha : s≤a+b
    · exact Vpow_support G.1 s h q e G.2 a b l
        (fun hb => hn ((mem_wide s h q e a b l).mpr ⟨hb,ha⟩))
    · have hbs : ¬ s ≤ b := by omega
      simp [c3,Polynomial.coeff_X_pow_mul',hbs]
  have hw := LinearMap.finrank_range_add_finrank_ker (quotientMap s S BT)
  rw [finrank_supp] at hw
  exact (Nat.add_le_add (Submodule.finrank_mono hi) hk).trans hw.le

theorem split_wide (s h q e : ℕ) :
    (wide s h q e).card =
      (∑ b ∈ Finset.range s, b * (e+q*s+1-q*b)) + (inputBox s h q e).card := by
  rw [wide,card_strip,Finset.sum_range_add,card_input]
  congr 1
  · apply Finset.sum_congr rfl
    intro b hb
    rw [add_zero,min_eq_right (Finset.mem_range.mp hb).le]
  · apply Finset.sum_congr rfl
    intro b _
    rw [add_zero,min_eq_left (by omega : s≤s+b),Nat.mul_add]
    congr 1
    omega

theorem strip_budget (s μ h q d e : ℕ) (hm : μ≤s) :
    (wide s h q e).card + (s-μ)*(μ*e) ≤
      (mult s μ q d e).card + (inputBox s h q e).card + s*(μ*d) + (s*s/2)*d := by
  have bound : ∀ b∈Finset.range s,
      b*(e+q*s+1-q*b) + (if b<s-μ then μ*e else 0) ≤
      min s (b+μ)*(e+q*s+1-(d+q*b)) + (μ*d + b*d) := by
    intro b hb
    have le := Nat.mul_le_mul_left q (Finset.mem_range.mp hb).le
    have hu : e+q*s+1-q*b ≤ (e+q*s+1-(d+q*b))+d := by omega
    have he : e ≤ (e+q*s+1-(d+q*b))+d := by omega
    have h1 := Nat.mul_le_mul_left b hu
    split_ifs with h
    · rw [min_eq_right (by omega : b+μ≤s)]
      have h2 := Nat.mul_le_mul_left μ he
      nlinarith only [h1,h2]
    · have h2 := Nat.mul_le_mul_right (e+q*s+1-(d+q*b)) (show b ≤ min s (b+μ) by
        have := Finset.mem_range.mp hb
        omega)
      nlinarith only [h1,h2,Nat.zero_le (μ*d)]
  have hs := Finset.sum_le_sum bound
  have cut : (Finset.range s).filter (fun b => b<s-μ) = Finset.range (s-μ) := by
    ext b; simp only [Finset.mem_filter,Finset.mem_range]; omega
  have hd : (∑ b∈Finset.range s, b) ≤ s*s/2 := by
    rw [Finset.sum_range_id]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hd' := Nat.mul_le_mul_right d hd
  rw [Finset.sum_add_distrib,← Finset.sum_filter,cut,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul] at hs
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at hs
  rw [← Finset.sum_mul] at hs
  rw [split_wide, mult, card_strip,← Nat.mul_assoc (s-μ)]
  omega

def upper (s h d μ e : ℕ) :=
  s*(h-μ)*e + s*(h+μ*d) + μ*μ*e + (s*s/2)*d

theorem rank_upper (S : Tri) (s μ h q d e : ℕ) (hS : OrdAtLeast μ S)
    (h0 : S.map (Polynomial.constantCoeff (R := Polynomial F)) ≠ 0)
    (hY : S.natDegree ≤ h) (hW : WtLE 0 q 1 d S) (hμh : μ ≤ h) (hμs : μ≤s) :
    finrank F (LinearMap.range (phi S s h q e)) ≤ upper s h d μ e := by
  have hr := rank_vs_boxes S s μ h q d e hS h0 hY hW
  have hc := strip_budget s μ h q d e hμs
  have hi := P64C7Counts.input_upper s h q e
  have he : upper s h d μ e + (s-μ)*(μ*e) =
      s*h*(e+1) + s*(μ*d) + (s*s/2)*d := by
    unfold upper
    have hh := congrArg (fun x => s*x*e) (Nat.sub_add_cancel hμh)
    have hs := congrArg (fun x => x*μ*e) (Nat.sub_add_cancel hμs)
    nlinarith only [hh,hs]
  omega

end ProximityPrize.SubmissionBinaryLower.P64Strip41
