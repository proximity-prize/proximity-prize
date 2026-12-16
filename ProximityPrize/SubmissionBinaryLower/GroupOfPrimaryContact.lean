import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp

-- Source unit MixedDegree.lean
section UnitOfMixedDegree
set_option Elab.async false

/-! The mixed seed degree charged when removing genuine polynomial multiples
in the 6402 interpolation. Scaling R by Z^q reduces additivity to the
promoted weighted degree on Y and Z. -/

namespace ProximityPrize.SubmissionBinaryLower.B6402MixedDegree
open Polynomial B6401ContactKerD B6401QuotInterp
set_option autoImplicit false

variable {K : Type*} [Field K]
local notation "CP" => ContactPoly (Polynomial K)

noncomputable def slopeScale (q : ℕ) : BiPoly (Polynomial K) :=
  C (C ((Polynomial.X : Polynomial K)^q))

noncomputable def tilt (q : ℕ) (f : CP) : CP :=
  f.comp (C (slopeScale q)*Polynomial.X)

noncomputable def mixed (q : ℕ) (f : CP) : ℕ := wYZ q (tilt q f)

theorem coeff_tilt (q : ℕ) (f : CP) (k j i : ℕ) :
    ((((tilt q f).coeff k).coeff j).coeff i) =
      (((f.coeff k).coeff j).coeff i) * (Polynomial.X : Polynomial K)^(q*k) := by
  unfold tilt slopeScale
  rw [comp_C_mul_X_coeff,← C_pow,← C_pow,coeff_mul_C,coeff_mul_C,←pow_mul]

theorem tilt_ne_zero (q : ℕ) {f : CP} (hf : f≠0) : tilt q f ≠ 0 := by
  have hs : slopeScale (K:=K) q ≠ 0 := by
    unfold slopeScale; exact C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))
  intro h
  apply hf
  exact (Polynomial.comp_C_mul_X_eq_zero_iff (p:=f) (mem_nonZeroDivisors_of_ne_zero hs)).mp h

theorem mixed_mul (q : ℕ) {f g : CP} (hf : f≠0) (hg : g≠0) :
    mixed q (f*g) = mixed q f + mixed q g := by
  unfold mixed tilt
  rw [mul_comp]
  exact wYZ_mul q (tilt_ne_zero q hf) (tilt_ne_zero q hg)

theorem mixed_le_iff (q bound : ℕ) (f : CP) :
    mixed q f ≤ bound ↔
      ∀ k j i, ((f.coeff k).coeff j).coeff i ≠ 0 →
        (((f.coeff k).coeff j).coeff i).natDegree + q*(j+k) ≤ bound := by
  unfold mixed
  rw [wYZ_le_iff]
  constructor
  · intro h k j i hn
    have hc : (((tilt q f).coeff k).coeff j).coeff i ≠ 0 := by
      rw [coeff_tilt]; exact mul_ne_zero hn (pow_ne_zero _ X_ne_zero)
    specialize h k j i hc
    rw [coeff_tilt,natDegree_mul hn (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at h
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.add_comm (q*j) (q*k)] using h
  · intro h k j i hn
    rw [coeff_tilt] at hn ⊢
    have hc := left_ne_zero_of_mul hn
    specialize h k j i hc
    rw [natDegree_mul hc (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.add_comm (q*j) (q*k)] using h

theorem at_most_input (q : ℕ) (f : CP) :
    mixed q f ≤ wYZ q f + q*f.natDegree := by
  rw [mixed_le_iff]
  intro k j i hn
  have hcoeff : f.coeff k ≠ 0 := by intro h; simp [h] at hn
  have hk := le_natDegree_of_ne_zero hcoeff
  have hseed := (wYZ_le_iff q _ f).mp le_rfl k j i hn
  rw [Nat.mul_add]
  have hkr := Nat.mul_le_mul_left q hk
  omega

/-- The hard coefficient of Y^4 R supplies the lower endpoint of the price test. -/
theorem quartic_lower (q : ℕ) (f : CP) (hd : (f.coeff 1).natDegree=4) :
    5*q ≤ mixed q f := by
  have ha : f.coeff 1 ≠ 0 := by intro he; simp [he] at hd
  have hc : (f.coeff 1).coeff 4 ≠ 0 := by
    simpa only [←hd,coeff_natDegree] using leadingCoeff_ne_zero.mpr ha
  let a := (f.coeff 1).coeff 4
  have hz : a.coeff a.natDegree ≠ 0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hc
  have h := (mixed_le_iff q _ f).mp le_rfl 1 4 a.natDegree hz
  omega

theorem cofactor_cap (q T : ℕ) {f g : CP} (hf : f≠0) (hg : g≠0)
    (h : mixed q (f*g) ≤ T) : mixed q g ≤ T-mixed q f := by
  rw [mixed_mul q hf hg] at h; omega

lemma coordinate_bound {F : Type*} [Field F] [CharP F 2] {wY W s dy D : ℕ} (hwY : 0 < wY)
    (c : KerDIdx wY W s → Polynomial F)
    (hw : mixed dy (∑ e : KerDIdx wY W s, cC (c e) * kerDBasisPoly e.1) ≤ D) :
    ∀ e : KerDIdx wY W s, c e ≠ 0 → (c e).natDegree + dy * (2 * e.1.2.2.1 + e.1.2.1 + e.1.1) ≤ D := by
  intro ⟨⟨k, r, b, a⟩, he⟩ hne
  have hr := ((mem_kerDIdxFinset_iff wY W s hwY k r b a).mp he).1
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · have hcoeff : (((∑ e : KerDIdx wY W s, cC (c e) * kerDBasisPoly e.1).coeff k).coeff (2 * b)).coeff (2 * a) =
        c ⟨(k, 0, b, a), he⟩ := by
      rw [coeff_sum_kerDBasisPoly hwY]; simp [he]
    have hle := (mixed_le_iff dy D _).mp hw k (2 * b) (2 * a) (hcoeff.symm ▸ hne)
    rw [hcoeff] at hle; simpa using hle
  · have hcoeff : (((∑ e : KerDIdx wY W s, cC (c e) * kerDBasisPoly e.1).coeff k).coeff (2 * b + 1)).coeff (2 * a) =
        c ⟨(k, 1, b, a), he⟩ := by
      rw [coeff_sum_kerDBasisPoly hwY]
      have h1 : (2 * b + 1) % 2 = 1 := by omega
      have h2 : (2 * a) % 2 = 0 := by omega
      have h3 : (2 * b + 1) / 2 = b := by omega
      have h4 : (2 * a) / 2 = a := by omega
      simp [h1, h2, h3, h4, he]
    have hle := (mixed_le_iff dy D _).mp hw k (2 * b + 1) (2 * a) (hcoeff.symm ▸ hne)
    rw [hcoeff] at hle; simpa using hle

lemma sum_bound {F : Type*} [Field F] [CharP F 2] {wY W s dy D : ℕ} (hwY : 0 < wY)
    (c : KerDIdx wY W s → Polynomial F)
    (hc : ∀ e : KerDIdx wY W s, c e ≠ 0 → (c e).natDegree + dy * (2 * e.1.2.2.1 + e.1.2.1 + e.1.1) ≤ D) :
    mixed dy (∑ e : KerDIdx wY W s, cC (c e) * kerDBasisPoly e.1) ≤ D := by
  rw [mixed_le_iff]
  intro k j i hnz
  rw [coeff_sum_kerDBasisPoly hwY] at hnz ⊢
  by_cases h00 : j % 2 = 0 ∧ i % 2 = 0
  · simp only [h00, and_self, ↓reduceIte] at hnz ⊢
    split_ifs at hnz ⊢ with hm1
    · have hle := hc ⟨(k, 0, j / 2, i / 2), hm1⟩ hnz
      dsimp only at hle
      have hj : 2 * (j / 2) + 0 = j := by omega
      rw [hj] at hle; exact hle
    · exact absurd rfl hnz
  · simp only [h00, ↓reduceIte] at hnz ⊢
    by_cases h10 : j % 2 = 1 ∧ i % 2 = 0
    · simp only [h10, and_self, ↓reduceIte] at hnz ⊢
      split_ifs at hnz ⊢ with hm2
      · have hle := hc ⟨(k, 1, j / 2, i / 2), hm2⟩ hnz
        dsimp only at hle
        have hj : 2 * (j / 2) + 1 = j := by omega
        rw [hj] at hle; exact hle
      · exact absurd rfl hnz
    · simp only [h10, ↓reduceIte] at hnz ⊢
      by_cases h01 : j % 2 = 0 ∧ i % 2 = 1 ∧ 0 < k
      · simp only [h01, and_self, ↓reduceIte] at hnz ⊢
        split_ifs at hnz ⊢ with hm3
        · have hle := hc ⟨(k - 1, 1, j / 2, i / 2), hm3⟩ hnz
          dsimp only at hle
          have hj : 2 * (j / 2) + 1 + (k-1) = j+k := by omega
          rw [hj] at hle; exact hle
        · exact absurd rfl hnz
      · simp only [h01, ↓reduceIte] at hnz; exact absurd rfl hnz

end ProximityPrize.SubmissionBinaryLower.B6402MixedDegree
end UnitOfMixedDegree

-- Source unit FilteredJets.lean
section UnitOfFilteredJets
set_option Elab.async false

/-! Refine the global interpolation of PR 694 by retaining the seed degree of
each local normal-form coefficient. All polynomial spaces below are the ones
in the promoted binary submission, with its original Lean 4.36 toolchain. -/

namespace ProximityPrize.SubmissionBinaryLower.B6402FilteredJets

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

def localWeight (e : ℕ × ℕ × ℕ × ℕ) : ℕ := e.1 + e.2.1 + 2*e.2.2.2

theorem reduction_preserves_weight (m s q j a b : ℕ) (idx : LocalBasisIdx m s)
    (hn : reduceMonomialCoords m s q j a b idx ≠ 0) :
    localWeight idx.1 = q+j+2*b := by
  induction a generalizing q j b with
  | zero =>
    simp only [reduceMonomialCoords] at hn
    split at hn
    · rename_i h; rw [h]; rfl
    · contradiction
  | succ a ih =>
    simp only [reduceMonomialCoords] at hn
    split at hn
    · contradiction
    · split at hn
      · dsimp only at hn
        split at hn
        · rename_i h; rw [h]; rfl
        · contradiction
      · dsimp only at hn
        by_cases h : reduceMonomialCoords m s q (j-2) a (b+1) idx = 0
        · rw [h, zero_add] at hn
          have := ih _ _ _ hn
          omega
        · have := ih _ _ _ h
          omega







end ProximityPrize.SubmissionBinaryLower.B6402FilteredJets
end UnitOfFilteredJets

-- Source unit PrimaryContact.lean
section UnitOfPrimaryContact
set_option Elab.async false

-- merged module ProductJets
section Merged_ProductJets
set_option Elab.async false

/-! Seed-degree bounds in the local quotient equations at q=1 and q=2.
The input weight includes the ordinate and the slope. -/

namespace ProximityPrize.SubmissionBinaryLower.B6402ProductJets
open Polynomial B6401ContactKerD B6401QuotInterp B6402FilteredJets
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K : Type*} [Field K]

/-- The zero coefficient consumes no seed variables, whatever its row weight. -/
def Fits (p : K[X]) (out cap : ℕ) : Prop := p ≠ 0 → p.natDegree+out≤ cap

private theorem fits_add {p r : K[X]} {out cap : ℕ} (hp : Fits p out cap)
    (hr : Fits r out cap) : Fits (p+r) out cap := by
  intro hn
  by_cases h : p=0
  · subst p; simpa using hr (by simpa using hn)
  by_cases h' : r=0
  · subst r; simpa using hp h
  have a:=hp h; have b:=hr h'; have := natDegree_add_le p r; omega

private theorem fits_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) {o c : ℕ}
    (h : ∀ i∈s, Fits (f i) o c) : Fits (∑ i ∈ s,f i) o c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Fits]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact fits_add (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem fits_comp {p r : K[X]} {h k o c : ℕ} (hp : Fits p h k)
    (hr : Fits r o (h+c)) : Fits (p*r) o (k+c) := by
  intro hn
  have a:=hp (left_ne_zero_of_mul hn); have b:=hr (right_ne_zero_of_mul hn)
  have := natDegree_mul_le (p:=p) (q:=r); omega

private theorem fits_shift {p r : K[X]} {o c a : ℕ} (hp : p.natDegree≤ a)
    (hr : Fits r o c) : Fits (p*r) o (a+c) := by
  apply fits_comp (h:=0) (k:=a)
  · simpa [Fits] using (fun _ : p ≠ 0 => hp)
  · simpa using hr

private theorem fits_mono {p : K[X]} {o c d : ℕ} (h : Fits p o c) (hcd : c≤ d) :
    Fits p o d := fun hn => (h hn).trans hcd

private theorem reduced (m s q j a b dy : ℕ) (idx : LocalBasisIdx m s) :
    Fits ((reduceMonomialCoords m s q j a b idx : ℕ) : K[X])
      (dy*localWeight idx.1) (dy*(q+j+2*b)) := by
  intro hn
  have hr : reduceMonomialCoords m s q j a b idx≠0 := by intro h; simp [h] at hn
  simp [reduction_preserves_weight m s q j a b idx hr]

private theorem tail (m s q j a b dy r : ℕ) (idx : LocalBasisIdx m s)
    (x : K) (y : K[X]) (hy : y.natDegree ≤ dy) (hr : r<2) :
    Fits (if r=0 then ((reduceMonomialCoords m s q j a b idx : ℕ) : K[X])
          else y*((reduceMonomialCoords m s q j a b idx : ℕ) : K[X]) +
            C x*((reduceMonomialCoords m s q (j+1) a b idx : ℕ) : K[X]) +
            ((reduceMonomialCoords m s (q+1) j a b idx : ℕ) : K[X]))
      (dy*localWeight idx.1) (dy*(q+j+2*b+r)) := by
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · simpa using reduced m s q j a b dy idx
  · simp only [one_ne_zero,↓reduceIte]
    apply fits_add
    · apply fits_add
      · convert fits_shift hy (reduced m s q j a b dy idx) using 1; ring
      · have h:=fits_shift (p:=C x) (a:=0) (by simp) (reduced m s q (j+1) a b dy idx)
        convert h using 1; ring
    · convert reduced (K:=K) m s (q+1) j a b dy idx using 1; ring

/-- One shifted global basis element times a local multiplier basis element.
The two indicated grades bound its nonzero output coefficient. -/
private theorem entry (m s dy k r b a u j v c : ℕ) (idx : LocalBasisIdx m s)
    (x : K) (y : K[X]) (hy : y.natDegree≤ dy) (hr : r<2) :
    Fits (∑ i ∈ Finset.range (a+1), ∑ h ∈ Finset.range (b+1),
      (Nat.choose a i : K[X]) * (C x ^ 2) ^ (a-i) *
        ((Nat.choose b h : K[X]) * (y^2)^(b-h)) *
        (if r=0 then ((reduceMonomialCoords m s u (k+j) (i+v) (h+c) idx : ℕ) : K[X])
         else y*((reduceMonomialCoords m s u (k+j) (i+v) (h+c) idx : ℕ) : K[X]) +
           C x*((reduceMonomialCoords m s u (k+1+j) (i+v) (h+c) idx : ℕ) : K[X]) +
           ((reduceMonomialCoords m s (u+1) (k+j) (i+v) (h+c) idx : ℕ) : K[X])))
       (dy*localWeight idx.1) (dy*(2*b+r+k)+dy*(u+j+2*c)) := by
  apply fits_sum; intro i _
  apply fits_sum; intro h hh
  have hb : h≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  have hx : ((Nat.choose a i : K[X])*(C x^2)^(a-i)).natDegree=0 := by
    rw [show ((Nat.choose a i : K[X])*(C x^2)^(a-i))=C ((Nat.choose a i : K)*(x^2)^(a-i)) by simp,natDegree_C]
  have hyy : ((Nat.choose b h : K[X])*(y^2)^(b-h)).natDegree ≤ 2*(b-h)*dy := by
    refine natDegree_mul_le.trans ?_
    simp only [natDegree_natCast,zero_add]
    refine natDegree_pow_le.trans ?_
    have hh' : (y^2).natDegree≤2*dy :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hy)
    calc (b-h)*(y^2).natDegree ≤ (b-h)*(2*dy) := Nat.mul_le_mul_left _ hh'
      _ = _ := by ring
  have hxy : (((Nat.choose a i : K[X])*(C x^2)^(a-i))*
      ((Nat.choose b h : K[X])*(y^2)^(b-h))).natDegree ≤ 2*(b-h)*dy :=
    natDegree_mul_le.trans (by omega)
  rw [show k+1+j=k+j+1 by omega]
  apply fits_mono (fits_shift hxy (tail m s u (k+j) (i+v) (h+c) dy r idx x y hy hr))
  have hb' : b-h+h=b := Nat.sub_add_cancel hb
  nlinarith only [congrArg (fun t : ℕ => 2*t*dy) hb']

theorem product_local_degree [CharP K 2] {wY W d m s dy H : ℕ}
    (hw : 0< wY) (x : K) (y : K[X]) (hy : y.natDegree≤ dy)
    (f : KerDIdx wY W d → K[X])
    (hf : B6402MixedDegree.mixed dy (∑ e : KerDIdx wY W d, cC (f e)*kerDBasisPoly e.1)≤ H)
    (β : ℕ × ℕ × ℕ × ℕ) (idx : LocalBasisIdx m s) :
    Fits (prodLocalNF (C x) y f β idx) (dy*localWeight idx.1) (H+dy*localWeight β) := by
  rcases β with ⟨u,j,v,c⟩
  unfold prodLocalNF
  apply fits_sum; intro e _
  rcases e with ⟨⟨k,r,b,a⟩,he⟩
  have hr := ((mem_kerDIdxFinset_iff wY W d hw k r b a).mp he).1
  apply fits_comp (h:=dy*(2*b+r+k)) (k:=H)
  · exact B6402MixedDegree.coordinate_bound hw f hf _
  · exact entry m s dy k r b a u j v c idx x y hy hr

theorem global_local_degree {wY W s m dy : ℕ} (hw : 0< wY) (x : K) (y : K[X])
    (hy : y.natDegree≤ dy) (e : KerDIdx wY W s) (idx : LocalBasisIdx m s) :
    Fits (kerDLocalNF m s (C x) y e.1 idx) (dy*localWeight idx.1)
      (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) := by
  rcases e with ⟨⟨k,r,b,a⟩,he⟩
  have hr := ((mem_kerDIdxFinset_iff wY W s hw k r b a).mp he).1
  simpa only [kerDLocalNF, zero_add,add_zero,mul_zero] using
    entry m s dy k r b a 0 0 0 0 idx x y hy hr

theorem primary_row_degree [CharP K 2] {wY W WF d m s k dy H T : ℕ}
    (hw : 0< wY) (x : K) (y : K[X]) (hy : y.natDegree≤ dy) (ht : H≤ T)
    (f : KerDIdx wY WF d → K[X]) (g : KerDIdx wY W s → K[X])
    (v : LocalBasisIdx (m-k) (s-d) → K[X])
    (hf : B6402MixedDegree.mixed dy (∑ e : KerDIdx wY WF d, cC (f e)*kerDBasisPoly e.1)≤ H)
    (hg : ∀ e : KerDIdx wY W s, Fits (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)
    (hv : ∀ i, Fits (v i) (dy*localWeight i.1) (T-H)) (idx : LocalBasisIdx m s) :
    Fits ((∑ e : KerDIdx wY W s, g e*kerDLocalNF m s (C x) y e.1 idx) -
          (∑ i : LocalBasisIdx (m-k) (s-d), v i*prodLocalNF (C x) y f i.1 idx))
      (dy*localWeight idx.1) T := by
  classical
  have a : Fits (∑ e : KerDIdx wY W s, g e*kerDLocalNF m s (C x) y e.1 idx) (dy*localWeight idx.1) T := by
    apply fits_sum; intro e _
    exact (by simpa using fits_comp (c:=0) (hg e) (by simpa using global_local_degree hw x y hy e idx))
  have b : Fits (∑ i : LocalBasisIdx (m-k) (s-d), v i*prodLocalNF (C x) y f i.1 idx) (dy*localWeight idx.1) T := by
    apply fits_sum; intro i _
    have hp := product_local_degree hw x y hy f hf i.1 idx
    have hc := fits_comp (c:=H) (hv i) (by simpa only [Nat.add_comm H] using hp)
    simpa only [Nat.sub_add_cancel ht] using hc
  have bn : Fits (-(∑ i : LocalBasisIdx (m-k) (s-d), v i*prodLocalNF (C x) y f i.1 idx)) (dy*localWeight idx.1) T := by
    simpa [Fits] using b
  simpa only [sub_eq_add_neg] using fits_add a bn

end ProximityPrize.SubmissionBinaryLower.B6402ProductJets

end Merged_ProductJets

-- merged module PrimaryContact
section Merged_PrimaryContact
set_option Elab.async false

/-! The refined number of seed coefficients suffices for the full primary
local congruence. Adapted from the normal-form argument in PR 694. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402PrimaryContact
open Polynomial B6401ContactKerD B6401QuotInterp B6402FilteredJets B6402ProductJets
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {K : Type*} [Field K] [CharP K 2]

theorem congruence_of_filtered_rows {wY W W_F d m s k dy H T : ℕ}
    (hwY : 0< wY) (hd : d≤ s) (x : K) (y : K[X]) (hy : y.natDegree≤ dy) (ht : H≤ T)
    (f_coord : KerDIdx wY W_F d → K[X]) (g : KerDIdx wY W s → K[X])
    (v : LocalBasisIdx (m-k) (s-d) → K[X])
    (hf : B6402MixedDegree.mixed dy (∑ e : KerDIdx wY W_F d, cC (f_coord e)*kerDBasisPoly e.1) ≤ H)
    (hg : ∀ e : KerDIdx wY W s, Fits (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)
    (hv : ∀ i, Fits (v i) (dy*localWeight i.1) (T-H))
    (tested : ∀ idx : LocalBasisIdx m s, ∀ n, n + dy*localWeight idx.1 ≤ T →
       ((∑ e : KerDIdx wY W s, g e*kerDLocalNF m s (C x) y e.1 idx) -
         ∑ j : LocalBasisIdx (m-k) (s-d), v j*prodLocalNF (C x) y f_coord j.1 idx).coeff n = 0) :
    twOrdGE ((∑ e : KerDIdx wY W s, locC (g e) * kerDLocalPoly (C x) y e.1) -
        (∑ e : KerDIdx wY W_F d, locC (f_coord e) * kerDLocalPoly (C x) y e.1) *
        (∑ j : LocalBasisIdx (m-k) (s-d), locC (v j)*localBasisElem j.1)) m := by
  classical
  have hNF_zero (idx : LocalBasisIdx m s) :
      (∑ e : KerDIdx wY W s, g e*kerDLocalNF m s (C x) y e.1 idx) -
        (∑ j : LocalBasisIdx (m-k) (s-d), v j*prodLocalNF (C x) y f_coord j.1 idx) = 0 := by
    by_contra hn
    have cap := primary_row_degree hwY x y hy ht f_coord g v hf hg hv idx hn
    have hz := tested idx _ cap
    rw [coeff_natDegree] at hz
    exact (leadingCoeff_ne_zero.mpr hn) hz
  have h1 : twOrdGE ((∑ e : KerDIdx wY W s, locC (g e) * kerDLocalPoly (C x) y e.1) -
      ∑ idx : LocalBasisIdx m s, locC (∑ e : KerDIdx wY W s, g e * kerDLocalNF m s (C x) y e.1 idx) *
        localBasisElem idx.1) m := by
    have hrew : (∑ e : KerDIdx wY W s, locC (g e) * kerDLocalPoly (C x) y e.1) -
        ∑ idx : LocalBasisIdx m s, locC (∑ e : KerDIdx wY W s, g e * kerDLocalNF m s (C x) y e.1 idx) *
          localBasisElem idx.1 =
        ∑ e : KerDIdx wY W s, locC (g e) *
          (kerDLocalPoly (C x) y e.1 -
            ∑ idx : LocalBasisIdx m s, locC (kerDLocalNF m s (C x) y e.1 idx) * localBasisElem idx.1) := by
      simp_rw [locC, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib (G := LocalPoly (Polynomial K))]
      apply Finset.sum_congr rfl; intro e _
      have hms : ∀ a b c : LocalPoly (Polynomial K), a * (b - c) = a * b - a * c := fun a b c =>
        eq_sub_of_add_eq (G := LocalPoly (Polynomial K)) (by rw [← mul_add, sub_add_cancel (G := LocalPoly (Polynomial K))])
      rw [hms]; congr 1
      refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
      simp only [map_mul, mul_assoc]
    rw [hrew]; apply twOrdGE_sum; intro e _
    have hmem := (mem_kerDIdxFinset_iff wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    simpa using twOrdGE_mul (twOrdGE_zero _)
      (twOrdGE_kerDLocalPoly_sub_NF m s (C x) y e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 hmem.1 hmem.2.1)
  have h2 : twOrdGE ((∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C x) y e1.1) *
      (∑ b : LocalBasisIdx (m - k) (s - d), locC (v b) * localBasisElem b.1) -
      ∑ idx : LocalBasisIdx m s, locC (∑ b : LocalBasisIdx (m - k) (s - d),
        v b * prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1) m := by
    have hrew : (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C x) y e1.1) *
        (∑ b : LocalBasisIdx (m - k) (s - d), locC (v b) * localBasisElem b.1) -
        ∑ idx : LocalBasisIdx m s, locC (∑ b : LocalBasisIdx (m - k) (s - d),
          v b * prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1 =
        ∑ b : LocalBasisIdx (m - k) (s - d), locC (v b) *
          ((∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C x) y e1.1) * localBasisElem b.1 -
            ∑ idx : LocalBasisIdx m s, locC (prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1) := by
      have h2a : (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C x) y e1.1) *
          (∑ b : LocalBasisIdx (m - k) (s - d), locC (v b) * localBasisElem b.1) =
          ∑ b : LocalBasisIdx (m - k) (s - d),
            (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C x) y e1.1) *
            (locC (v b) * localBasisElem b.1) := Finset.mul_sum _ _ _
      have h2b : (∑ idx : LocalBasisIdx m s, locC (∑ b : LocalBasisIdx (m - k) (s - d),
            v b * prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1) =
          ∑ b : LocalBasisIdx (m - k) (s - d), ∑ idx : LocalBasisIdx m s,
            locC (v b * prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1 := by
        trans ∑ idx : LocalBasisIdx m s, ∑ b : LocalBasisIdx (m - k) (s - d),
            locC (v b * prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1
        · apply Finset.sum_congr rfl; intro idx _; unfold locC; simp only [map_sum, Finset.sum_mul]
        · exact Finset.sum_comm
      rw [h2a, h2b, ← Finset.sum_sub_distrib (G := LocalPoly (Polynomial K))]
      apply Finset.sum_congr rfl; intro b _
      have hms : ∀ a b' c : LocalPoly (Polynomial K), a * (b' - c) = a * b' - a * c := fun a b' c =>
        eq_sub_of_add_eq (G := LocalPoly (Polynomial K)) (by rw [← mul_add, sub_add_cancel (G := LocalPoly (Polynomial K))])
      rw [hms]
      refine congrArg₂ (· - ·) (by rw [← mul_assoc, mul_comm _ (locC (v b)), mul_assoc]) ?_
      refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
      unfold locC; simp only [map_mul, mul_assoc]
    rw [hrew]; apply twOrdGE_sum; intro b _
    have hb := ((mem_localBasisFinset_iff (m - k) (s - d) _ _ _ _).mp b.2).1
    simpa using twOrdGE_mul (twOrdGE_zero _)
      (twOrdGE_prodLocal_sub_NF (by omega) hd (C x) y f_coord b.1 hb)
  have hNF_eq : (∑ idx : LocalBasisIdx m s, locC (∑ e : KerDIdx wY W s,
      g e * kerDLocalNF m s (C x) y e.1 idx) * localBasisElem idx.1) =
      ∑ idx : LocalBasisIdx m s, locC (∑ b : LocalBasisIdx (m - k) (s - d),
        v b * prodLocalNF (C x) y f_coord b.1 idx) * localBasisElem idx.1 := by
    apply Finset.sum_congr rfl; intro idx _; rw [sub_eq_zero.mp (hNF_zero idx)]
  have hcomb := twOrdGE_sub h1 h2
  rwa [hNF_eq, sub_sub_sub_cancel_right] at hcomb

/-- On the primary kernel the local multiplier is unique. This prevents
the local variables alone from accounting for a strict surplus. -/
theorem multiplier_unique {A : Type*} [CommRing A] [IsDomain A] {F : LocalPoly A}
    {m k s d : ℕ} (v : LocalBasisIdx (m-k) (s-d) → A)
    (hF : twOrdGE F k) (hexact : ∃ i j, i+j=k ∧ twCoeff F i j ≠ 0)
    (hprod : twOrdGE (F*(∑ j : LocalBasisIdx (m-k) (s-d), locC (v j)*localBasisElem j.1)) m) :
    ∀ j, v j=0 := by
  by_cases hk : k< m
  · apply localBasis_linearIndependent_mod (m-k) (s-d) v
    by_contra hn
    have bad := not_twOrdGE_mul_of_exact_ord hF hexact hn
    rw [Nat.add_sub_cancel' hk.le] at bad
    exact bad hprod
  · intro j
    have hm : m-k=0 := by omega
    have h := ((mem_localBasisFinset_iff (m-k) (s-d) _ _ _ _).mp j.2).2.1
    omega

end ProximityPrize.SubmissionBinaryLower.B6402PrimaryContact

end Merged_PrimaryContact
end UnitOfPrimaryContact
