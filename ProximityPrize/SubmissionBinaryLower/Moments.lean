import ProximityPrize.SubmissionBinaryLower.PrimarySystem
set_option Elab.async false

-- merged module CombinedInterpolation
section Merged_CombinedInterpolation
set_option Elab.async false

/-! Interpolate over the original seed field. A surplus counts all primary
coefficients, extra missed-fibre rows and their auxiliary columns together. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402CombinedInterpolation
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402PrimarySystem B6402QuotientDimension
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {K ι β ε : Type*} [Field K] [CharP K 2] [Fintype ι] [Fintype β] [Fintype ε]
variable {w W WF s d q T H : ℕ}

theorem interpolate (hw : 0<w) (hd : d≤s) (hH : H≤T)
    (m k : ι → ℕ) (x : ι → K) (y : ι → K[X]) (hy : ∀ i, (y i).natDegree≤q)
    (fc : KerDIdx w WF d → K[X]) (F : ContactPoly (Polynomial K))
    (hF : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : B6402MixedDegree.mixed q F≤H)
    (hirr : Irreducible F) (hR : 0<F.natDegree) (dF : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (ord : ∀ i, twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i, ∃ a b, a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b ≠ 0)
    (extra : ((Global K w W s q T × Aux K m k s d q T H) × (β → K)) →ₗ[K] (ε → K))
    (extra_unique : ∀ z, extra ((0,0),z)=0 → z=0)
    (surplus : (∑ i, Fintype.card (Seeds (m i) s q T)) + Fintype.card ε +
        Fintype.card (Slots w (W-wdeg w F) (s-F.natDegree) q (T-B6402MixedDegree.mixed q F)) <
        Fintype.card (Slots w W s q T) +
        (∑ i, Fintype.card (Seeds (m i-k i) (s-d) q (T-H))) + Fintype.card β) :
    ∃ (u : Global K w W s q T) (v : Aux K m k s d q T H) (z : β → K),
      extra ((u,v),z)=0 ∧ resultant F (source q T u) F.natDegree s≠0 ∧
      (∀ i, twOrdGE (localized (x i) (y i) (decode (width q T) u) -
         localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i)) ∧
      contactDeriv (source q T u)=0 ∧ (source q T u).natDegree≤s ∧
        wdeg w (source q T u)≤W ∧ B6402MixedDegree.mixed q (source q T u)≤T := by
  classical
  let rows := ((primary m k x y fc).comp (LinearMap.fst K _ (β → K))).prod extra
  let out := (LinearMap.fst K (Global K w W s q T) (Aux K m k s d q T H)).comp (LinearMap.fst K _ (β → K))
  have hfc := hF ▸ height
  have unique : ∀ a, rows a=0 → out a=0 → a=0 := by
    rintro ⟨⟨u,v⟩,z⟩ hz hu
    have hp : primary m k x y fc (u,v)=0 := congrArg Prod.fst hz
    have he : extra ((u,v),z)=0 := congrArg Prod.snd hz
    change u=0 at hu
    have hv : v=0 := zero_aux m k x y fc hw hd hH hy hfc ord exactOrd (u,v) hp hu
    subst u; subst v
    have hh := extra_unique z he
    subst z; rfl
  have hdim : Module.finrank K (Rows K m s q T × (ε → K)) +
      Module.finrank K (Global K w (W-wdeg w F) (s-F.natDegree) q (T-B6402MixedDegree.mixed q F)) <
      Module.finrank K ((Global K w W s q T × Aux K m k s d q T H) × (β → K)) := by
    simpa only [Rows,Global,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype] using surplus
  obtain ⟨⟨⟨u,v⟩,z⟩,hz,hout⟩ := exists_outside_multiples rows out (multiples F w W s q T) unique hdim
  have hp : primary m k x y fc (u,v)=0 := congrArg Prod.fst hz
  exact ⟨u,v,z,congrArg Prod.snd hz,proper_resultant F w W s q T hw hirr hR dF hirrK u hout,
    kernel_contact m k x y fc hw hd hH hy hfc (u,v) hp,source_bounds hw u⟩

end ProximityPrize.SubmissionBinaryLower.B6402CombinedInterpolation

end Merged_CombinedInterpolation

-- merged module Moments
section Merged_Moments
set_option Elab.async false

/-! The exact dimension of a graded seed-coordinate space, with explicit
conditions excluding natural-subtraction truncation. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402Moments
open B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402QuotientSpace
open B6402PrimarySystem B6402FilteredJets
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem widths {α : Type*} [Fintype α] (v : α → ℕ) (q T : ℕ)
    (cap : ∀ a,q*v a≤T+1) :
    Fintype.card (Indices (fun a => T+1-q*v a)) + q*(∑ a,v a) =
      Fintype.card α*(T+1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  calc _ = ∑ _ : α, (T+1) :=
          Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (cap i))
       _ = _ := by simp

def globalSlope (w W s : ℕ) :=
  ∑ k ∈ Finset.range (s+1), ∑ r ∈ Finset.range 2,
    if k+r≤s ∧ k*(w-1)+r*w≤W then
      let rem := W-(k*(w-1)+r*w)
      let n := rem/(2*w)
      k*((n+1)*(rem/2+1)-w*n*(n+1)/2)
    else 0

/-- Group the slope exponent by its outer parity block as in PR 694. -/
theorem slope_sum (wY W s : ℕ) (hwY : 0<wY) :
    (∑ e ∈ kerDIdxFinset wY W s,e.1) = globalSlope wY W s := by
  unfold kerDIdxFinset globalSlope
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro r _
      by_cases hkr : k + r ≤ s
      · simp only [hkr, ↓reduceIte, true_and]
        by_cases hcost : k * (wY - 1) + r * wY ≤ W
        · simp only [hcost, ↓reduceIte]
          rw [Finset.sum_biUnion]
          · trans ∑ b ∈ Finset.range ((W - (k * (wY - 1) + r * wY)) / (2 * wY) + 1),
                k * ((W - (k * (wY - 1) + r * wY) - 2 * b * wY) / 2 + 1)
            · apply Finset.sum_congr rfl; intro b _
              rw [Finset.sum_image]
              · simp [Finset.sum_const, smul_eq_mul, mul_comm]
              · intro a1 _ a2 _ h; exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
            · rw [←Finset.mul_sum, sum_parity_block_eq wY (W-(k*(wY-1)+r*wY)) hwY]
          · intro b1 _ b2 _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_image] at hx1 hx2
            rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
            exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
        · simp [hcost]
      · simp [hkr]
    · intro r1 _ r2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      split_ifs at hx1 <;> [skip; simp at hx1; simp at hx1]
      split_ifs at hx2 <;> [skip; simp at hx2; simp at hx2]
      simp only [Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, h⟩
      exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  · intro k1 _ k2 _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_biUnion] at hx1 hx2
    rcases hx1 with ⟨r1, _, hx1⟩; rcases hx2 with ⟨r2, _, hx2⟩
    split_ifs at hx1 <;> [skip; simp at hx1; simp at hx1]
    split_ifs at hx2 <;> [skip; simp at hx2; simp at hx2]
    simp only [Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨_, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

theorem global_moment (w W s : ℕ) (hw : 0<w) :
    (∑ e : KerDIdx w W s,grade e.1)=yWeightSumClosed w W s+globalSlope w W s := by
  rw [Finset.sum_coe_sort]
  simp only [grade,Finset.sum_add_distrib]
  rw [←yWeightSum_eq_closed w W s hw,←slope_sum w W s hw]
  simp only [yWeightSum,Finset.sum_add_distrib]

theorem global_grade_le (w W s : ℕ) (hw : 1<w) (e : KerDIdx w W s) :
    grade e.1 ≤ W/(w-1) := by
  rcases e with ⟨⟨k,r,b,a⟩,he⟩
  have bound := ((mem_kerDIdxFinset_iff w W s (by omega) k r b a).mp he).2.2
  apply (Nat.le_div_iff_mul_le (by omega : 0<w-1)).mpr
  change (2*b+r+k)*(w-1)≤W
  have h := Nat.mul_le_mul_left (2*b+r) (Nat.sub_le w 1)
  nlinarith only [h,bound]

theorem local_grade_le (m s : ℕ) (e : LocalBasisIdx m s) : localWeight e.1 ≤ s+2*m := by
  rcases e with ⟨⟨u,j,a,b⟩,he⟩
  have h := (mem_localBasisFinset_iff m s u j a b).mp he
  change u+j+2*b≤s+2*m; omega

theorem global_dim (w W s q T : ℕ) (hw : 1<w) (hcap : q*(W/(w-1))≤T+1) :
    Fintype.card (Slots w W s q T) + q*(∑ e : KerDIdx w W s,grade e.1) =
      varsKerDExact w W s*(T+1) := by
  have h := widths (fun e : KerDIdx w W s => grade e.1) q T
    (fun e => (Nat.mul_le_mul_left q (global_grade_le w W s hw e)).trans hcap)
  rwa [card_kerDIdx _ _ _ (by omega)] at h

theorem local_dim (m s q T : ℕ) (hc : q*(s+2*m)≤T+1) :
    Fintype.card (Seeds m s q T) + q*(∑ e : LocalBasisIdx m s,localWeight e.1) = rankKerD m s*(T+1) := by
  have h := widths (fun e : LocalBasisIdx m s => localWeight e.1) q T
    (fun e => (Nat.mul_le_mul_left q (local_grade_le m s e)).trans hc)
  rwa [card_localBasisIdx] at h

end ProximityPrize.SubmissionBinaryLower.B6402Moments

end Merged_Moments
