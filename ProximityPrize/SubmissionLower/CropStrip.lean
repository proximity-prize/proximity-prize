import ProximityPrize.SubmissionLower.LegacyPart165
import ProximityPrize.SubmissionLower.CropLocal
import ProximityPrize.SubmissionLower.LegacyPart168
set_option linter.all false
set_option Elab.async false

section AgMerge_CropRank
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop
open Finset Koala7000.TriNodeRank

private def width (w a : ℕ) := min a (min (w-a) (w/2))
private def entry (S q w t a i : ℕ) : ℤ :=
  let r := width w a
  (((S : ℤ) - q + w - 2 * a + r - 2 * i - max 0 ((w : ℤ) - t - r + i)).toNat : ℤ)

private theorem layer_as_sum (S q w t : ℕ) (ht : t ≤ w) (hq : w ≤ q) :
    (triLayerRank S q w t (w/2) : ℤ) =
      ∑ a ∈ range (t+1), ∑ i ∈ range (width w a + 1), entry S q w t a i := by
  simp only [triLayerRank, min_eq_right (ht.trans hq), min_eq_left ht, Nat.cast_sum, width, entry]

/-- When the derivative degree cap t drops by one, at least this many
independent local conditions disappear from grade q. -/
theorem layer_drop (S q w t : ℕ) (ht : t ≤ w) (hq : w ≤ q) (ht' : w < 2*t)
    (hs : 2*S + 3*w ≤ 4*t + 2*q) :
    ((w : ℤ) - t + 1) * (S - (q : ℤ) + t) ≤
      3 * ((triLayerRank S q w t (w/2) : ℤ) - triLayerRank S q w (t-1) (w/2)) := by
  classical
  let v := w - t
  let m := (S + t + 2 - q) / 3
  let rect := range (v+1) ×ˢ range m
  let allRows : Finset (Σ _a : ℕ, ℕ) := (range t).sigma fun a => range (width w a + 1)
  let inj : ℕ × ℕ → (Σ _a : ℕ, ℕ) := fun z => ⟨z.1 + z.2, z.2⟩
  let diff (a i : ℕ) := entry S q w t a i - entry S q w (t-1) a i
  have hwidth (j i : ℕ) (h : (j,i) ∈ rect) :
      width w (j+i) = j+i ∧ j+i < t ∧ 3*i + q < S + t ∧ j+t ≤ w := by
    simp only [rect, mem_product, mem_range, v, m] at h
    unfold width
    omega
  have hcnt : (∑ _z ∈ rect, (1:ℤ)) ≤ ∑ z ∈ allRows, diff z.1 z.2 := by
    refine Finset.sum_le_sum_of_injOn inj ?_ ?_ ?_ ?_
    · rintro ⟨j,i⟩ _ ⟨j',i'⟩ _ he
      have ha := congrArg Sigma.fst he
      have hb := congrArg (fun z : Σ _a : ℕ, ℕ => z.2) he
      change j+i = j'+i' at ha
      change i = i' at hb
      exact Prod.ext (by omega) hb
    · intro z hz
      obtain ⟨⟨j,i⟩,h,rfl⟩ := mem_image.mp hz
      obtain ⟨hw,ha,_⟩ := hwidth j i h
      simp only [inj, allRows, mem_sigma, mem_range, hw]
      omega
    · rintro ⟨j,i⟩ h
      obtain ⟨hw,ha,hi,hj⟩ := hwidth j i h
      simp only [inj, diff, entry, hw]
      omega
    · rintro ⟨a,i⟩ _ _
      simp only [diff, entry]
      omega
  have hsum : ∑ z ∈ allRows, diff z.1 z.2 =
      (∑ a ∈ range t, ∑ i ∈ range (width w a + 1), entry S q w t a i) -
      ∑ a ∈ range t, ∑ i ∈ range (width w a + 1), entry S q w (t-1) a i := by
    simp only [allRows, sum_sigma, diff, sum_sub_distrib]
  rw [hsum] at hcnt
  simp only [rect, sum_const, nsmul_eq_mul, mul_one, card_product, card_range,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcnt
  have hcnt' : ((w : ℤ) - t + 1) * (S - (q : ℤ) + t) ≤
      3 * (((v : ℤ) + 1) * m) := by
    have hm : (S : ℤ) - q + t ≤ 3 * m := by unfold m; omega
    have hv : (w : ℤ) - t + 1 = v + (1 : ℤ) := by unfold v; omega
    rw [hv]
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ (v:ℤ)+1 by omega)]
  have htail : 0 ≤ ∑ i ∈ range (width w t + 1), entry S q w t t i :=
    sum_nonneg fun _ _ => by unfold entry; positivity
  rw [layer_as_sum _ _ _ _ ht hq, layer_as_sum _ _ _ _ (by omega) hq,
      show t-1+1 = t by omega, sum_range_succ]
  linarith only [hcnt',hcnt,htail]

/-- Loss from grades d+1 through d+m inclusive, bounding the difference
between the t and t-1 triangular images. -/
theorem rank_drop (S d m w t : ℕ) (ht : t ≤ w) (hq : w ≤ d) (ht' : w < 2*t)
    (hs : 2*S + 3*w ≤ 4*t + 2*d) :
    ((w : ℤ) - t + 1) * m * (2 * (S + (t : ℤ)) - (2 * (d : ℤ) + m + 1)) ≤
    6 * ((triRank S (d+m) w t (w/2) : ℤ) - triRank S (d+m) w (t-1) (w/2) -
          triRank S d w t (w/2) + triRank S d w (t-1) (w/2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := layer_drop S (d+m+1) w t ht (by omega) ht' (by omega)
    have hrec (t' : ℕ) : triRank S (d + (m+1)) w t' (w/2) =
        triRank S (d+m) w t' (w/2) + triLayerRank S (d+m+1) w t' (w/2) := by
      unfold triRank
      rw [show d+(m+1) = d+m+1 by omega, sum_range_succ]
    rw [hrec t, hrec (t-1)]
    push_cast at h ⊢
    linarith only [ih,h]

end Atlas71.Crop
end AgMerge_CropRank

section AgMerge_CropCover
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop
noncomputable section
open K1_14 (L)
open Koala7000.TriNodeRank

/-- Accumulate a linear cost over the removed corner of the support. -/
def fee (P : ℕ) (c r : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => fee P c r n + ((P : ℤ) - n) * (2 * (n + (1 : ℤ))) * (c + r * (n + (1 : ℤ)))

theorem fee_total (P : ℕ) (c r : ℤ) :
    6 * fee P c r P = (P : ℤ)*(P+1)*(P+2)*(2*c+(P+1)*r) := by
  have gen (n : ℕ) : 6 * fee P c r n =
      6*((P : ℤ)+1)*c*n*(n+1) + 2*((P+1)*r-c)*n*(n+1)*(2*n+1) - 3*r*n^2*(n+1)^2 := by
    induction n with
    | zero => simp [fee]
    | succ n ih =>
      rw [fee, mul_add, ih]
      push_cast
      ring
  rw [gen]
  ring

def keep (D w P n : ℕ) (e : Fin 3 →₀ ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ n → e 1 + e 2 = w-P+j → e 0 + e 1 + e 2 ≤ D - 2*j

/-- The image is covered by triangular images with decreasing degree limits. -/
def cover (S D w P : ℕ) : ℕ → Submodule L (LocalJet L)
  | 0 => box S D w (w-P) (w/2)
  | n+1 => box S (D-2*(n+1)) w (w-P+n+1) (w/2) ⊔ cover S D w P n

theorem cover_finite (S D w P n : ℕ) : Module.Finite L (cover S D w P n) := by
  induction n with
  | zero => exact box_finite _ _ _ _ _
  | succ n ih =>
    rw [cover]
    have := box_finite S (D-2*(n+1)) w (w-P+n+1) (w/2)
    infer_instance

theorem cover_support (S D w P n : ℕ) (e : Fin 3 →₀ ℕ)
    (he : TriSupport D w (w-P+n) (w/2) e) (hk : keep D w P n e) :
    ∃ d t', TriSupport d w t' (w/2) e ∧ box S d w t' (w/2) ≤ cover S D w P n := by
  induction n with
  | zero => exact ⟨D,w-P,he,le_rfl⟩
  | succ n ih =>
    rw [cover]
    by_cases h : e 1 + e 2 = w-P+n+1
    · have hdeg := hk (n+1) (by omega) le_rfl (by omega)
      refine ⟨D-2*(n+1),w-P+n+1,?_,le_sup_left⟩
      unfold TriSupport at he ⊢
      omega
    · obtain ⟨d,t,hd,hin⟩ := ih (by unfold TriSupport at he ⊢; omega)
        (fun j hj hjn => hk j hj (by omega))
      exact ⟨d,t,hd,hin.trans le_sup_right⟩

private theorem box_le {S d d' w t t' u : ℕ} (hd : d ≤ d') (ht : t ≤ t') :
    box S d w t u ≤ box S d' w t' u := by
  rintro _ ⟨⟨Q,hQ⟩,rfl⟩
  have hQ' : Q ∈ LocalTri L S d' w t' u := by
    intro e a hnot
    apply hQ e a
    rintro ⟨⟨hg,ha,hu,hw⟩,hS⟩
    exact hnot ⟨⟨hg.trans hd, ha.trans ht, hu, hw⟩,hS⟩
  exact ⟨⟨Q,hQ'⟩,rfl⟩

private theorem head_le (S D w P n : ℕ) :
    box S (D - 2*n) w (w-P+n) (w/2) ≤ cover S D w P n := by
  cases n with
  | zero => simp only [cover, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, le_refl]
  | succ n =>
    rw [cover]
    exact le_sup_left

private theorem box_rank (S D w t u : ℕ) :
    Module.finrank L (box S D w t u) = triRank S D w t u :=
  triOrdContact_finrank_eq L S D w t u

private theorem cover_step (S D w P n : ℕ) :
    Module.finrank L (cover S D w P (n+1)) +
      triRank S (D-2*(n+1)) w (w-P+n) (w/2) ≤
    triRank S (D-2*(n+1)) w (w-P+n+1) (w/2) + Module.finrank L (cover S D w P n) := by
  let U := box S (D-2*(n+1)) w (w-P+n+1) (w/2)
  let V := cover S D w P n
  have hu : Module.Finite L U := box_finite _ _ _ _ _
  have hv : Module.Finite L V := cover_finite _ _ _ _ _
  have hint : box S (D-2*(n+1)) w (w-P+n) (w/2) ≤ U ⊓ V :=
    le_inf (box_le le_rfl (by omega))
      ((box_le (show D-2*(n+1) ≤ D-2*n by omega) le_rfl).trans (head_le S D w P n))
  have h := Submodule.finrank_mono hint
  rw [box_rank] at h
  have he := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [← box_rank S (D-2*(n+1)) w (w-P+n+1) (w/2)]
  change Module.finrank L (U ⊔ V : Submodule L (LocalJet L)) + _ ≤ Module.finrank L U + Module.finrank L V
  rw [← he]
  exact Nat.add_le_add_left h _

def locBase (S D w P : ℕ) : ℤ := 2 * ((S : ℤ) + w - P - D) - 1

theorem cover_bound (S D w P n : ℕ) (hw : 2*P ≤ w) (hd : w + 2*P ≤ D)
    (hs : 2*S + 8*P ≤ w + 2*D) (hn : n ≤ P) :
    6 * (Module.finrank L (cover S D w P n) : ℤ) + fee P (locBase S D w P) 4 n ≤
      6 * (triRank S D w (w-P+n) (w/2) : ℤ) := by
  induction n with
  | zero => simp [cover, box_rank, fee]
  | succ n ih =>
    have hprev := ih (by omega)
    let d := D - 2*(n+1)
    let t := w-P+n+1
    have hdrop := rank_drop S d (2*(n+1)) w t (by unfold t; omega)
      (by unfold d; omega) (by unfold t; omega) (by unfold d t; omega)
    rw [show d + 2*(n+1) = D by unfold d; omega, show t - 1 = w-P+n by unfold t; omega] at hdrop
    have hstep : (Module.finrank L (cover S D w P (n+1)) : ℤ) +
        triRank S d w (w-P+n) (w/2) ≤
        triRank S d w t (w/2) + (Module.finrank L (cover S D w P n) : ℤ) := by
      exact_mod_cast cover_step S D w P n
    have ht : (t : ℤ) = w - (P : ℤ) + n + 1 := by unfold t; omega
    have hdeg : (d : ℤ) = D - 2 * (n + (1 : ℤ)) := by unfold d; omega
    rw [ht, hdeg] at hdrop
    rw [fee]
    change _ ≤ 6 * (triRank S D w t (w/2) : ℤ)
    unfold locBase at hprev ⊢
    push_cast at hdrop
    linarith only [hdrop,hstep,hprev]

end
end Atlas71.Crop
end AgMerge_CropCover

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop
noncomputable section
open K1_14 (L)
open Koala6971.Order2 (Source2 coeffAt2 coeffAt2_add coeffAt2_smul grade2 jetOrder2)
open Koala7000.TriNodeRank Koala7000.Plucker
open scoped Classical

def floorDeg (w P shift : ℕ) (U : Submodule L Source2) : Prop :=
  ∀ F ∈ U, ∀ e ∈ F.support, w-P ≤ e 1 + e 2 → shift ≤ (F.coeff e).natDegree

private def factors (A B : ℕ) : ℤ := ((A : ℤ) + 1) * (B + 1)
private def cost (A B w t k W q shift : ℕ) : ℤ :=
  factors A B * ((w : ℤ) - t + 1) * ((W : ℤ) + w - shift - q * (k : ℤ))

/-- Delete the slice of grade q and derivative degree t. Only coordinates
at or above the degree floor have to be recorded. -/
private theorem remove_grade (D A B w P t k W q shift : ℕ)
    (hq : q ≤ D) (ht : t ≤ w) (hP : w-P ≤ t) (hW : D*k + shift ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B k W)
    (hmin : floorDeg w P shift U) :
    ∃ V : Submodule L Source2, V ≤ U ∧
    (Module.finrank L U : ℤ) ≤ Module.finrank L V + cost A B w t k W q shift ∧
    ∀ F ∈ V, ∀ e ∈ F.support, e 1 + e 2 = t → grade2 e ≠ q := by
  let card := W + w - shift - q*k
  let J := Fin (A+1) × Fin (B+1) × Fin (w-t+1) × Fin card
  let exp (r : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![q-t,t-r,r]
  let seed (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i,j]
  let Φ : U →ₗ[L] (J → L) :=
    { toFun := fun F x => coeffAt2 F.1 (exp x.2.2.1) (shift+x.2.2.2) (seed x.1 x.2.1)
      map_add' := fun F G => by
        funext x
        exact coeffAt2_add _ _ _ _ _
      map_smul' := fun c F => by
        funext x
        exact coeffAt2_smul _ _ _ _ _ }
  let embed : LinearMap.ker Φ →ₗ[L] Source2 := U.subtype.comp (LinearMap.ker Φ).subtype
  have hinj : Function.Injective embed := by
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  refine ⟨LinearMap.range embed, ?_, ?_, ?_⟩
  · rintro F ⟨x,rfl⟩
    exact x.1.2
  · have hnull := Φ.finrank_range_add_finrank_ker
    have hrange := (LinearMap.range Φ).finrank_le
    have heq : (Module.finrank L (J → L) : ℤ) = cost A B w t k W q shift := by
      have hcard : (card : ℤ) = (W : ℤ) + w - shift - q*(k : ℤ) := by
        have hqk := Nat.mul_le_mul_right k hq
        unfold card
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Module.finrank_self, mul_one, J, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub ht, hcard, cost, factors]
      ring
    rw [LinearMap.finrank_range_of_inj hinj, ← heq]
    omega
  · rintro F ⟨x,rfl⟩ e he ht' hq'
    let F := x.1.1
    have hF : F ∈ U := x.1.2
    change e ∈ F.support at he
    let a := (F.coeff e).natDegree
    have ha : shift ≤ a := hmin F hF e he (ht' ▸ hP)
    have hlead : (F.coeff e).coeff a ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
    obtain ⟨s,hs⟩ := MvPolynomial.support_nonempty.mpr hlead
    have hne : coeffAt2 F e a s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hel : triWeightedEligible D w w (w/2) A B k W e a s := by
      by_contra hn
      exact hne (hU hF e a s hn)
    obtain ⟨⟨_,_,_,hww⟩,⟨h0,h1⟩,hdeg⟩ := hel
    rw [hq'] at hdeg
    unfold jetOrder2 at hdeg
    let j : J := (⟨s 0,by omega⟩,⟨s 1,by omega⟩,⟨e 2,by omega⟩,⟨a-shift,by unfold card; omega⟩)
    have h0' := congrFun (LinearMap.mem_ker.mp x.2) j
    change coeffAt2 F (exp (e 2)) (shift+(a-shift)) (seed (s 0) (s 1)) = 0 at h0'
    have heq : exp (e 2) = e := by
      unfold grade2 at hq'
      ext i
      fin_cases i <;> simp [exp] <;> omega
    have heq' : seed (s 0) (s 1) = s := by
      ext i
      fin_cases i <;> simp [seed]
    rw [heq,heq',Nat.add_sub_of_le ha] at h0'
    exact hne h0'

private theorem remove_strip (D A B w P t k W d m shift : ℕ)
    (hd : d + m ≤ D) (ht : t ≤ w) (hP : w-P ≤ t) (hW : D*k + shift ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B k W)
    (hmin : floorDeg w P shift U) :
    ∃ V : Submodule L Source2, V ≤ U ∧
    2 * (Module.finrank L U : ℤ) ≤ 2 * Module.finrank L V +
      factors A B * ((w : ℤ) - t + 1) * m * (2 * ((W : ℤ) + w - shift) - k*(2*(d:ℤ)+m+1)) ∧
    ∀ F ∈ V, ∀ e ∈ F.support, e 1 + e 2 = t → grade2 e ≤ d+m → grade2 e ≤ d := by
  induction m with
  | zero => exact ⟨U,le_rfl,by simp,fun _ _ _ _ _ h => h⟩
  | succ m ih =>
    obtain ⟨V,hV,hstep,hkeep⟩ := ih (by omega)
    have : Module.Finite L V := Module.Finite.of_injective (Submodule.inclusion hV)
      (Submodule.inclusion_injective hV)
    obtain ⟨V',hV',hstep',hkeep'⟩ := remove_grade D A B w P t k W (d+m+1) shift
      (by omega) ht hP hW V (hV.trans hU) (fun F hF => hmin F (hV hF))
    refine ⟨V',hV'.trans hV,?_,?_⟩
    · unfold cost at hstep'
      push_cast at hstep' ⊢
      linarith only [hstep,hstep']
    · intro F hF e he htop hdeg
      have hne := hkeep' F hF e he htop
      exact hkeep F (hV' hF) e he htop (by omega)

def ambBase (D w k W shift : ℕ) : ℤ := 2 * ((W : ℤ) + w - shift) - k*(2*(D:ℤ)+1)

theorem remove_corner (D A B w P k W n shift : ℕ)
    (hd : 2*P ≤ D) (hw : P ≤ w) (hn : n ≤ P) (hW : D*k + shift ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B k W)
    (hmin : floorDeg w P shift U) :
    ∃ V : Submodule L Source2, V ≤ U ∧
    2 * (Module.finrank L U : ℤ) ≤ 2 * Module.finrank L V +
      ((A : ℤ) + 1) * (B+1) * fee P (ambBase D w k W shift) (2*k) n ∧
    ∀ F ∈ V, ∀ e ∈ F.support, keep D w P n e := by
  induction n with
  | zero => exact ⟨U,le_rfl,by simp [fee],fun _ _ _ _ _ _ _ => by omega⟩
  | succ n ih =>
    obtain ⟨V,hV,hstep,hkeep⟩ := ih (by omega)
    have : Module.Finite L V := Module.Finite.of_injective (Submodule.inclusion hV)
      (Submodule.inclusion_injective hV)
    let t := w-P+n+1
    let d := D-2*(n+1)
    obtain ⟨V',hV',hstep',hkeep'⟩ := remove_strip D A B w P t k W d (2*(n+1)) shift
      (by unfold d; omega) (by unfold t; omega) (by unfold t; omega) hW V (hV.trans hU)
      (fun F hF => hmin F (hV hF))
    refine ⟨V',hV'.trans hV,?_,?_⟩
    · have ht : (t : ℤ) = w - (P : ℤ) + n + 1 := by unfold t; omega
      have hdeg : (d : ℤ) = D - 2 * (n + (1 : ℤ)) := by unfold d; omega
      rw [ht,hdeg] at hstep'
      unfold factors at hstep'
      rw [fee]
      unfold ambBase at hstep ⊢
      push_cast at hstep'
      linarith only [hstep,hstep']
    · intro F hF e he j hj hjn ht
      by_cases h : j ≤ n
      · exact hkeep F (hV' hF) e he j hj h ht
      have hj' : j = n+1 := by omega
      subst j
      have hdeg : grade2 e ≤ D := by
        have hlead := Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
        obtain ⟨s,hs⟩ := MvPolynomial.support_nonempty.mpr hlead
        have hel : triWeightedEligible D w w (w/2) A B k W e (F.coeff e).natDegree s := by
          by_contra hnot
          exact MvPolynomial.mem_support_iff.mp hs (hU (hV (hV' hF)) e _ s hnot)
        exact hel.1.1
      exact hkeep' F hF e he ht (by unfold d; omega)

end
end Atlas71.Crop
